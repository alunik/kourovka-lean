import K516.MachinePrim
import K516.MachineBridge
import K516.RE

/-! A fixed counter program with a halting set whose complement is not c.e. -/
namespace K516.Counter

open Cmd Encodable

/-- A bounded evaluation of a machine code, with zero indicating success. -/
theorem hard_test : ∃ f : ℕ → ℕ → ℕ, Primrec₂ f ∧
    ¬ REPred (fun n => ¬ ∃ k, f n k = 0) := by
  obtain ⟨g,hg,h⟩ := re_checker (ComputablePred.halting_problem_re 0)
  let D (n : ℕ) := (decode (α := Nat.Partrec.Code) n).getD .zero
  have hd : Primrec D := Primrec.option_getD.comp Primrec.decode (Primrec.const Nat.Partrec.Code.zero)
  let f := fun n k => if g (D n,k) then 0 else 1
  have hf : Primrec₂ f :=
    Primrec.ite (Primrec.eq.comp (hg.comp ((hd.comp Primrec.fst).pair Primrec.snd))
      (Primrec.const true)) (Primrec.const 0) (Primrec.const 1)
  refine ⟨f,hf,fun hre => ComputablePred.halting_problem_not_re 0 ?_⟩
  refine (re_comp (f := encode) hre Computable.encode).of_eq ?_
  intro c
  simp [f,D,h c]

/-- A loop preserving a predicate can only terminate in a state satisfying it
and with the guard register empty. -/
private theorem loop_result {i : ℕ} {c : Cmd} {s t : Mem} (R : Mem → Prop)
    (hb : ∀ v w, R v → v i ≠ 0 → Runs c (down v i) w → R w)
    (h : Runs (loop i c) s t) (hs : R s) : R t ∧ t i = 0 := by
  generalize he : loop i c = d at h
  induction h with
  | skip | inc | seq => cases he
  | done h => cases he; exact ⟨hs,h⟩
  | more h h₁ _ _ ih =>
    cases he
    exact ih (hb _ _ hs h h₁) rfl

private def Test (f : ℕ → ℕ → ℕ) (c : Cmd) :=
  ∀ s, ∃ t, Runs c s t ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = f (t 0) (t 1)

private theorem test_program {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ c : Cmd, Test f c := by
  obtain ⟨c,hc⟩ := compiler (Nat.Primrec'.prim_iff₂.mpr hf) 2 Fin.val (fun j => j.isLt)
  refine ⟨c,fun s => ?_⟩
  obtain ⟨t,ht,h2,ht'⟩ := hc s
  refine ⟨t,ht,ht' 0 (by decide),ht' 1 (by decide),?_⟩
  rw [h2,ht' 0 (by decide),ht' 1 (by decide)]
  rw [inputs_cons,inputs_cons]
  rfl

private def check (f : ℕ → ℕ → ℕ) (n : ℕ) (s : Mem) := s 0 = n ∧ s 2 = f n (s 1)

variable {f : ℕ → ℕ → ℕ} {c : Cmd}

private theorem advance (hc : Test f c) {s : Mem} {n : ℕ} (hs : check f n s) :
    ∃ t, Runs (seq (inc 1) c) (down s 2) t ∧ check f n t ∧ t 1 = s 1 + 1 := by
  obtain ⟨t,ht,h0,h1,h2⟩ := hc (up (down s 2) 1)
  have ha : t 0 = n := by simpa [up,down,hs.1] using h0
  exact ⟨t,.seq .inc ht,⟨ha,by rwa [ha] at h2⟩,by simpa [up,down] using h1⟩

private theorem reach_test (hc : Test f c) {n k : ℕ} (hk : f n k = 0) {s : Mem}
    (hs : check f n s) (hle : s 1 ≤ k) : ∃ t, Runs (loop 2 (seq (inc 1) c)) s t := by
  generalize hm : k - s 1 = m
  induction m generalizing s with
  | zero =>
    have he : s 1 = k := by omega
    exact ⟨s,.done (by rw [hs.2,he,hk])⟩
  | succ m ih =>
    by_cases hz : s 2 = 0
    · exact ⟨s,.done hz⟩
    obtain ⟨t,ht,hc',ht'⟩ := advance hc hs
    obtain ⟨u,hu⟩ := ih hc' (by omega) (by omega)
    exact ⟨u,.more hz ht hu⟩

private theorem search_iff (hc : Test f c) (n : ℕ) :
    (∃ t, Runs (seq c (loop 2 (seq (inc 1) c))) (init n) t) ↔ ∃ k, f n k = 0 := by
  obtain ⟨s,hs,hs0,hs1,hs2⟩ := hc (init n)
  have h : check f n s := ⟨hs0,by rw [hs2,hs0]; rfl⟩
  constructor
  · rintro ⟨t,ht⟩
    cases ht with
    | seq h₁ h₂ =>
      cases hs.unique h₁
      have inv : ∀ v w, check f n v → v 2 ≠ 0 → Runs (seq (inc 1) c) (down v 2) w →
          check f n w := by
        intro v w hv _ hw
        obtain ⟨u,hu,hc',_⟩ := advance hc hv
        exact (hu.unique hw) ▸ hc'
      obtain ⟨hv,hz⟩ := loop_result _ inv h₂ h
      exact ⟨t 1,hv.2.symm.trans hz⟩
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht⟩ := reach_test hc hk h (by simp [hs1,init])
    exact ⟨t,.seq hs ht⟩

theorem hard_cmd : ∃ d : Cmd, ¬ REPred fun n => ¬ ∃ t, Runs d (init n) t := by
  obtain ⟨f,hf,h⟩ := hard_test
  obtain ⟨c,hc⟩ := test_program hf
  exact ⟨seq c (loop 2 (seq (inc 1) c)),fun hr =>
    h (hr.of_eq fun n => not_congr (search_iff hc n))⟩

end K516.Counter

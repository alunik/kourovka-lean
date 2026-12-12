import Kourovka1751.PeelRun

open Filter Topology Set
noncomputable section
namespace K1751.Peel
universe u

variable {I : Type u} [LinearOrder I] [OrderBot I]

/-- An infinite sequence of hits has arbitrarily late weak records on some tail. -/
theorem records [WellFoundedLT I] (a : ℕ → I) (hit : ℕ → Prop) (limit : ℕ → ℕ)
    (skipped : ∀ i, ¬hit i → a i = ⊥)
    (late : ∀ k, ∃ j, k ≤ j ∧ hit j)
    (bound : ∀ k j, k ≤ j → hit j → (∀ l, k ≤ l → l ≤ j → a l ≤ a j) → j < limit k) :
    False := by
  have tailMax : ∀ k, ∃ j, k ≤ j ∧ ∀ l, k ≤ l → a l ≤ a j := by
    intro k
    let m := max k (limit k)
    have hkm : k ≤ m := le_max_left ..
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.Icc k m) a
      ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hkm⟩⟩
    refine ⟨j, (Finset.mem_Icc.mp hj).1, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hnm : n ≤ m
      · exact hmax n (Finset.mem_Icc.mpr ⟨hn,hnm⟩)
      by_cases h : hit n
      · by_contra! hbig
        apply hnm
        have hl := bound k n hn h (by
          intro l hl hln
          rcases hln.eq_or_lt with he|hlt
          · exact he ▸ le_rfl
          · exact le_trans (ih l hlt hl) hbig.le)
        exact hl.le.trans (le_max_right ..)
      · rw [skipped _ h]
        exact bot_le
  let S := {b : I | ∃ k, ∀ l, k ≤ l → a l ≤ b}
  have hS : S.Nonempty := by
    obtain ⟨j,_,hj⟩ := tailMax 0
    exact ⟨a j, 0, hj⟩
  obtain ⟨b,⟨k,hb⟩,hmin⟩ := wellFounded_lt.has_min S hS
  let m := max k (limit k)
  have small : ∀ j, m ≤ j → hit j → a j < b := by
    intro j hj h
    by_contra! hbig
    have hjk : k ≤ j := (le_max_left ..).trans hj
    exact (not_lt_of_ge ((le_max_right ..).trans hj))
      (bound k j hjk h fun l hl _ => le_trans (hb l hl) hbig)
  obtain ⟨j,hj,hmax⟩ := tailMax m
  apply hmin (a j) ⟨m,hmax⟩
  by_cases h : hit j
  · exact small j hj h
  · rw [skipped _ h]
    obtain ⟨l,hl,h⟩ := late m
    exact lt_of_le_of_lt bot_le (small l hl h)

variable {G : Type u} [Group G] [TopologicalSpace G] {B : Subgroup G}

namespace Trace
variable {P : Pairing G} (T : Trace P)

/-- A residual is unaffected by earlier stages. Starting the trace anew at
that residual gives the same tail as the original trace. -/
theorem restart (fresh : ∀ n x j, j < n → T.d j (T.r n x) = 1)
    (n : ℕ) (x : G) {m : ℕ} (hm : n ≤ m) :
    T.r m (T.r n x) = T.r m x := by
  induction m, hm using Nat.le_induction with
  | base =>
    suffices ∀ j, j ≤ n → T.r j (T.r n x) = T.r n x from this n le_rfl
    intro j
    induction j with
    | zero => exact fun _ => T.start _
    | succ j ih =>
      intro hj
      rw [T.step, ih (Nat.le_of_succ_le hj), fresh n x j hj, P.atOne]
  | succ m _ ih => rw [T.step, T.step m x, ih]

/-- Compose the right factors obtained from the two possible orientations.
All factors lie below the common rank bound, hence so does their product. -/
theorem chain (R : Ranks G I B)
    (factor : ∀ n x, ∃ h, R.r h ≤ R.r (T.d n x) ∧ x = P.cut (T.d n x) x * h)
    (x : G) (a : I) {k m : ℕ} (hkm : k ≤ m)
    (hb : ∀ l, k ≤ l → l < m → R.r (T.d l (T.r l x)) ≤ a) :
    ∃ h, R.r h ≤ a ∧ T.r k x = T.r m x * h := by
  induction m, hkm using Nat.le_induction with
  | base =>
    exact ⟨1, ((R.base 1).mpr B.one_mem).symm ▸ bot_le, (mul_one _).symm⟩
  | succ m hm ih =>
    obtain ⟨h,hh,he⟩ := ih (fun l hl hlm => hb l hl (Nat.lt_succ_of_lt hlm))
    obtain ⟨b,hb',he'⟩ := factor m (T.r m x)
    refine ⟨b * h,
      (R.mul _ _).trans (max_le (hb'.trans (hb m hm (Nat.lt_succ_self _))) hh), ?_⟩
    rw [he, ← mul_assoc, T.step, ← he']

/-- A nonterminating trace never enters the base subgroup. A weak record
center at stage j then forces the growth function at the start of the tail
to exceed j. This contradicts the record lemma. -/
theorem terminate [WellFoundedLT I] (R : Ranks G I B) (F : G → ℕ)
    (fresh : ∀ n x j, j < n → T.d j (T.r n x) = 1)
    (supply : ∀ x, ∃ n, T.d n x = x)
    (baseDone : ∀ b ∈ B, ∃ n, T.r n b = 1)
    (factor : ∀ n x, ∃ h, R.r h ≤ R.r (T.d n x) ∧ x = P.cut (T.d n x) x * h)
    (grow : ∀ n x, T.d n x ≠ 1 → P.cut (T.d n x) x ∉ B →
      ∀ h, R.r h ≤ R.r (T.d n x) → n < F (P.cut (T.d n x) x * h))
    (x : G) : ∃ n, T.r n x = 1 := by
  by_contra! bad
  have outside : ∀ k, T.r k x ∉ B := by
    intro k hk
    obtain ⟨m,hm⟩ := baseDone _ hk
    have eq := (T.stable hm (le_max_left m k)).1
    rw [T.restart fresh k x (le_max_right m k)] at eq
    exact bad _ eq
  refine records (fun n => R.r (T.d n (T.r n x))) (fun n => T.d n (T.r n x) ≠ 1)
    (fun k => F (T.r k x)) ?_ ?_ ?_
  · intro i hi
    rw [not_not.mp hi]
    exact (R.base _).mpr B.one_mem
  · intro k
    by_contra! skipAll
    obtain ⟨j,hj⟩ := supply (T.r k x)
    have hkj : k ≤ j := by
      by_contra! h
      exact bad k (hj.symm.trans (fresh k x j h))
    have he : T.r j x = T.r k x := by
      clear hj
      induction j, hkj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact (T.skip j x (skipAll j hj)).trans ih
    exact bad k (hj.symm.trans (by rw [← he]; exact skipAll j hkj))
  · intro k j hkj hj hmax
    obtain ⟨h,hh,he⟩ := T.chain R factor x (R.r (T.d j (T.r j x))) (Nat.le_succ_of_le hkj)
      (fun l hl hlj => hmax l hl (Nat.le_of_lt_succ hlj))
    rw [he, T.step]
    exact grow j (T.r j x) hj (by rw [← T.step]; exact outside _) h hh

end Trace
end K1751.Peel

import K516.RE

/-! Certificates for paths of arbitrary finite length in a recursively enumerable graph. -/

namespace K516

open Relation

variable {α : Type} [Primcodable α]

private def step (f : (α × α) × ℕ → Bool) (s : α × Bool) (x : α × ℕ) : α × Bool :=
  (x.1, s.2 && f ((s.1,x.1),x.2))

private theorem prim_step {f : (α × α) × ℕ → Bool} (hf : Primrec f) :
    Primrec₂ (step f) := by
  open Primrec in
    exact (fst.comp snd).pair (Primrec.and.comp (snd.comp fst)
      (hf.comp (((fst.comp fst).pair (fst.comp snd)).pair (snd.comp snd))))

/-- Check consecutive edges, remembering the last vertex and whether all checks passed. -/
theorem reachable_re {R : α → α → Prop} (hR : REPred fun x : α × α => R x.1 x.2)
    (start : α) : REPred (ReflTransGen R start) := by
  obtain ⟨f,hf,h⟩ := re_checker hR
  let run (l : List (α × ℕ)) := l.foldl (step f) (start,true)
  have hrun : Primrec run := by
    exact Primrec.list_foldl (h := fun _ x => step f x.1 x.2) Primrec.id
      (Primrec.const (start,true)) ((prim_step hf).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂
  have happ (l : List (α × ℕ)) (x : α × ℕ) : run (l ++ [x]) = step f (run l) x := by
    simp [run]
  have hy : PrimrecPred fun x : α × List (α × ℕ) => run x.2 = (x.1,true) :=
    Primrec.eq.comp (hrun.comp Primrec.snd) (Primrec.fst.pair (Primrec.const true))
  refine (re_prim_exists (p := fun a l => run l = (a,true)) hy).of_eq ?_
  intro a
  constructor
  · rintro ⟨l, hl⟩
    induction l using List.reverseRecOn generalizing a with
    | nil =>
      change (start,true) = (a,true) at hl
      rw [← (Prod.mk.inj hl).1]
    | append_singleton l x ih =>
      rw [happ] at hl
      obtain ⟨hx,hv⟩ := Prod.mk.inj hl
      obtain ⟨ho,he⟩ := Bool.and_eq_true_iff.mp hv
      rw [← hx]
      exact (ih (run l).1 (by simp [← ho])).tail ((h ((run l).1,x.1)).mpr ⟨x.2,he⟩)
  · intro ha
    induction ha with
    | refl => exact ⟨[],rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨k,hk⟩ := (h (b,c)).mp hbc
      exact ⟨l ++ [(c,k)], by rw [happ,hl]; simp [step,hk]⟩

/-- The labels occurring on finite paths from a fixed starting pair are c.e. -/
theorem paths_re {R : ℕ × ℕ → ℕ → ℕ × ℕ → Prop}
    (hR : REPred fun t : (ℕ × ℕ) × ℕ × (ℕ × ℕ) => R t.1 t.2.1 t.2.2)
    (start : ℕ × ℕ) :
    REPred fun n => ∃ a b, ReflTransGen (fun u v => ∃ i, R u i v) start a ∧ R a n b := by
  have he : REPred fun t : (ℕ × ℕ) × (ℕ × ℕ) => ∃ i, R t.1 i t.2 := by
    apply re_exists (p := fun (t : (ℕ × ℕ) × (ℕ × ℕ)) i => R t.1 i t.2)
    exact re_comp (f := fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (t.1.1,t.2,t.1.2)) hR
      ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst)))
  have hr := reachable_re (R := fun u v => ∃ i, R u i v) he start
  let P (a : ℕ × ℕ) := ReflTransGen (fun u v => ∃ i, R u i v) start a
  apply re_exists (p := fun n a => ∃ b, P a ∧ R a n b)
  apply re_exists (p := fun (t : ℕ × ℕ × ℕ) b => P t.2 ∧ R t.2 t.1 b)
  exact re_and (re_comp (f := fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => t.1.2) hr
      (Computable.snd.comp Computable.fst))
    (re_comp (f := fun t : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => (t.1.2,t.1.1,t.2)) hR
      ((Computable.snd.comp Computable.fst).pair
      ((Computable.fst.comp Computable.fst).pair Computable.snd)))

end K516

import K131.Defs

open Equiv
open scoped Classical
noncomputable section
namespace K131.Mode
variable {T X I : Type}

/-- The colors are the orbits of the component action. -/
abbrev Label (H : PG X) := Set.range (Orb H)
def lab (H : PG X) : X → Label H := Set.rangeFactorization (Orb H)
def labs (H : PG X) (v : I → X) : I → Label H := fun i => lab H (v i)

theorem lab_eq_iff (H : PG X) (x y : X) : lab H y = lab H x ↔ y ∈ Orb H x := by
  constructor
  · intro h
    have e : Orb H y = Orb H x := congrArg Subtype.val h
    rw [← e]
    exact ⟨1, H.one_mem, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    apply Subtype.ext
    change Orb H (g x) = Orb H x
    ext u
    constructor
    · rintro ⟨f,hf,h⟩
      exact ⟨f * g, H.mul_mem hf hg, h⟩
    · rintro ⟨f,hf,h⟩
      refine ⟨f * g⁻¹, H.mul_mem hf (H.inv_mem hg), ?_⟩
      change f (g.symm (g x)) = u
      simpa only [symm_apply_apply] using h

abbrev Fiber (a : I → T) (t : T) := {i : I // a i = t}
def count (a : I → T) (t : T) := Nat.card (Fiber a t)
abbrev Matching (a b : I → T) := {σ : Perm I // ∀ i, a (σ i) = b i}

/-- Match positions of a given color independently for each color. -/
def splitMatch (a b : I → T) :
    Matching a b ≃ ((t : T) → Fiber b t ≃ Fiber a t) where
  toFun σ t := Equiv.subtypeEquiv σ.val (fun i => by
    change b i = t ↔ a (σ.val i) = t
    rw [σ.property i])
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext t
    apply Equiv.ext
    rintro ⟨i,hi⟩
    subst t
    rfl

theorem mem_iff_matching (H : PG X) (v y : I → X) :
    y ∈ Orb (W H I) v ↔ Nonempty (Matching (labs H v) (labs H y)) := by
  constructor
  · rintro ⟨g,⟨σ,f,hf,h⟩,rfl⟩
    exact ⟨⟨σ,fun i => ((lab_eq_iff H (v (σ i)) (g v i)).mpr
      ⟨f i, hf i, (h v i).symm⟩).symm⟩⟩
  · rintro ⟨⟨σ,e⟩⟩
    have ha : ∀ i, ∃ f ∈ H, f (v (σ i)) = y i :=
      fun i => (lab_eq_iff H (v (σ i)) (y i)).mp (e i).symm
    choose f hf he using ha
    exact ⟨act σ f, act_mem σ hf, funext he⟩

variable [Fintype I]

theorem sum_counts [Fintype T] (a : I → T) : ∑ t, count a t = Fintype.card I := by
  unfold count Fiber
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv a), Nat.card_eq_fintype_card]

theorem mem_of_counts (H : PG X) (v y : I → X)
    (h : count (labs H v) = count (labs H y)) : y ∈ Orb (W H I) v := by
  apply (mem_iff_matching H v y).mpr
  refine ⟨(splitMatch _ _).symm fun t => Fintype.equivOfCardEq ?_⟩
  simpa only [count, Nat.card_eq_fintype_card] using congrFun h.symm t

theorem count_matching [Fintype T] (a b : I → T) (h : Nonempty (Matching a b)) :
    Nat.card (Matching a b) = ∏ t, (count a t).factorial := by
  rw [Nat.card_congr (splitMatch a b), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro t _
  let e := splitMatch a b (Classical.choice h) t
  exact (Nat.card_congr (equivCongr e (Equiv.refl (Fiber a t)))).trans Nat.card_perm

theorem prod_counts [Fintype T] (a : I → T) (w : T → ℕ) :
    (∏ i, w (a i)) = ∏ t, w t ^ count a t := by
  rw [← Fintype.prod_fiberwise' a w]
  simp [count, Fiber, Nat.card_eq_fintype_card]

variable [Fintype X]

/-- Mark a tuple in the product orbit by a matching to the original
positions. Alternatively, choose the matching first, then the entries. -/
def markedEquiv (H : PG X) (v : I → X) :
    (Σ y : Orb (W H I) v, Matching (labs H v) (labs H y.val)) ≃
    (Σ σ : Perm I, (i : I) → Fiber (lab H) (labs H v (σ i))) where
  toFun p := ⟨p.2.val, fun i => ⟨p.1.val i, (p.2.property i).symm⟩⟩
  invFun p :=
    let y := fun i => (p.2 i).val
    let σ : Matching (labs H v) (labs H y) := ⟨p.1, fun i => (p.2 i).property.symm⟩
    ⟨⟨y, (mem_iff_matching H v y).mpr ⟨σ⟩⟩, σ⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem wt_formula (H : PG X) (v : I → X) :
    wt (W H I) v * (∏ t, (count (labs H v) t).factorial) =
      (Fintype.card I).factorial * (∏ t, count (lab H) t ^ count (labs H v) t) := by
  have h := Nat.card_congr (markedEquiv H v)
  rw [Nat.card_sigma, Nat.card_sigma] at h
  have hl (y : Orb (W H I) v) : Nat.card (Matching (labs H v) (labs H y.val)) =
      ∏ t, (count (labs H v) t).factorial :=
    count_matching _ _ ((mem_iff_matching H v _).mp y.property)
  have hr (σ : Perm I) : Nat.card ((i : I) → Fiber (lab H) (labs H v (σ i))) =
      ∏ t, count (lab H) t ^ count (labs H v) t := by
    rw [Nat.card_pi]
    exact (Fintype.prod_equiv σ (fun i => count (lab H) (labs H v (σ i)))
        (fun i => count (lab H) (labs H v i)) (fun _ => rfl)).trans
      (prod_counts (labs H v) (count (lab H)))
  simp only [hl, hr, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm] at h
  simpa only [wt, Nat.card_eq_fintype_card] using h

end K131.Mode

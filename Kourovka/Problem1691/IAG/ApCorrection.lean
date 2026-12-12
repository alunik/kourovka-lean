import IAG.Basic

set_option autoImplicit false
noncomputable section
namespace IAG.Approximation
open FreeGroup (of)
universe u
variable {X : Type u}

private theorem hom_span {G : Type u} [Group G] (f g : FreeGroup X →* G)
    {S : Set X} (h : ∀ x ∈ S, f (of x) = g (of x)) {w : FreeGroup X}
    (hw : w ∈ span S) : f w = g w := by
  have he : Set.EqOn f g (of '' S) := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  exact MonoidHom.eqOn_closure he hw

private def tri (c : X → FreeGroup X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift (fun x => of x * c x)

private theorem tri_of (c : X → FreeGroup X) (x : X) :
    tri c (of x) = of x * c x :=
  FreeGroup.lift_apply_of

private theorem tri_inv {T : Set X} {c d : X → FreeGroup X}
    (hc : ∀ x, c x ∈ span T) (hd : ∀ x ∈ T, d x = 1) (hi : ∀ x, d x * c x = 1) :
    Function.LeftInverse (tri d) (tri c) := by
  have hm : (tri d).comp (tri c) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    have he : tri d (c x) = c x := by
      apply hom_span (tri d) (MonoidHom.id _) (S := T) _ (hc x)
      intro y hy
      rw [tri_of, hd y hy, mul_one]
      rfl
    change tri d (tri c (of x)) = of x
    rw [tri_of, map_mul, he, tri_of, mul_assoc, hi x, mul_one]
  intro w
  exact DFunLike.congr_fun hm w

/-- Simultaneously right multiply letters by words in an untouched alphabet. -/
theorem triangular {S T : Set X} (ht : T ⊆ S) (c : X → FreeGroup X)
    (hc : ∀ x, c x ∈ span T) (hfix : ∀ x ∈ T, c x = 1)
    (hout : ∀ x ∉ S, c x = 1) :
    ∃ b : Aut X, Supp b S ∧ ∀ x, b (of x) = of x * c x := by
  let d : X → FreeGroup X := fun x => (c x)⁻¹
  have hd : ∀ x, d x ∈ span T := fun x => (span T).inv_mem (hc x)
  have hdf : ∀ x ∈ T, d x = 1 := by
    intro x hx
    simp only [d, hfix x hx, inv_one]
  let b : Aut X :=
    { toFun := tri c
      invFun := tri d
      left_inv := tri_inv hc hdf (fun x => inv_mul_cancel (c x))
      right_inv := tri_inv hd hfix (fun x => mul_inv_cancel (c x))
      map_mul' := map_mul (tri c) }
  have hm : span T ≤ span S := Subgroup.closure_mono (Set.image_mono ht)
  refine ⟨b, ⟨?_, ?_⟩, tri_of c⟩
  · intro x hx
    have hgen : of x ∈ span S := Subgroup.subset_closure ⟨x, hx, rfl⟩
    change tri c (of x) ∈ span S ∧ tri d (of x) ∈ span S
    rw [tri_of, tri_of]
    exact ⟨(span S).mul_mem hgen (hm (hc x)), (span S).mul_mem hgen (hm (hd x))⟩
  · intro x hx
    change tri c (of x) = of x
    rw [tri_of, hout x hx, mul_one]

theorem ab_span {S : Set X} (v : Aut X)
    (h : ∀ x ∈ S, Abelianization.of (v (of x)) = Abelianization.of (of x))
    {w : FreeGroup X} (hw : w ∈ span S) :
    Abelianization.of (v w) = Abelianization.of w :=
  hom_span (Abelianization.of.comp v.toMonoidHom) Abelianization.of h hw

theorem ab_apply (v : Aut X) {z w : FreeGroup X}
    (h : Abelianization.of z = Abelianization.of w) :
    Abelianization.of (v z) = Abelianization.of (v w) := by
  exact congrArg (Abelianization.map v.toMonoidHom) h

theorem ab_inv (v : Aut X) (w : FreeGroup X)
    (h : Abelianization.of (v w) = Abelianization.of w) :
    Abelianization.of (v⁻¹ w) = Abelianization.of w := by
  have he := ab_apply v⁻¹ h.symm
  rwa [MulAut.inv_apply_self] at he

/-- The discrepancy between renaming a word before applying v and leaving it
unchanged has a representative in the two copies of the prescribed alphabet. -/
theorem discrepancy {D Y : Set X} (r : Equiv.Perm X) (v : Aut X)
    (hr : ∀ x ∈ Y \ D, r x = x)
    (hv : ∀ x ∈ D, Abelianization.of (v (of x)) = Abelianization.of (of x))
    (hv' : ∀ x ∈ D, v (of (r x)) = of (r x)) :
    ∃ f : FreeGroup X →* FreeGroup X, (∀ w, f w ∈ span (D ∪ (r '' D))) ∧
      ∀ w ∈ span Y, Abelianization.of (v (ren r w)) * Abelianization.of (f w) =
        Abelianization.of (v w) := by
  classical
  let g : X → FreeGroup X := fun x => if x ∈ D then (of (r x))⁻¹ * of x else 1
  let f := FreeGroup.lift g
  refine ⟨f, ?_, ?_⟩
  · have hm : Set.range g ⊆ span (D ∪ (r '' D)) := by
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ D
      · simp only [g, ite_eq_left hx]
        apply Subgroup.mul_mem
        · apply Subgroup.inv_mem
          exact Subgroup.subset_closure ⟨r x, Or.inr ⟨x, hx, rfl⟩, rfl⟩
        · exact Subgroup.subset_closure ⟨x, Or.inl hx, rfl⟩
      · simp only [g, ite_eq_right hx]
        exact Subgroup.one_mem _
    intro w
    exact FreeGroup.range_lift_le hm ⟨w, rfl⟩
  · let u := Abelianization.of.comp v.toMonoidHom
    let l := (u.comp (ren r).toMonoidHom) * (Abelianization.of.comp f)
    intro w hw
    apply hom_span l u (S := Y) _ hw
    intro x hx
    change Abelianization.of (v (ren r (of x))) * Abelianization.of (FreeGroup.lift g (of x)) =
      Abelianization.of (v (of x))
    have hrx : ren r (of x) = of (r x) := FreeGroup.map.of
    rw [hrx, FreeGroup.lift_apply_of]
    by_cases h : x ∈ D
    · rw [hv' x h, hv x h]
      simp only [g, ite_eq_left h, map_mul, map_inv, mul_inv_cancel_left]
    · rw [hr x ⟨hx, h⟩]
      simp only [g, ite_eq_right h, map_one, mul_one]

end IAG.Approximation

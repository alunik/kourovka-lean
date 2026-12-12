import K1618.MaxZorn

/-! Passing from a total preorder to the quotient, and pulling back convex kernels. -/
namespace K1618.MaxQuot

variable {G : Type*} [Group G]

theorem quotient_order {N : Subgroup G} [N.Normal] (had : Admissible N) :
    ∃ _ : LinearOrder (G ⧸ N), MulLeftMono (G ⧸ N) ∧ MulRightMono (G ⧸ N) := by
  classical
  obtain ⟨-, R, hR⟩ := had
  let q := QuotientGroup.mk' N
  let r := Function.surjInv (QuotientGroup.mk'_surjective N)
  have qr : ∀ a, q (r a) = a := Function.surjInv_eq _
  have aux : ∀ x y, q x = q y → R x y := by
    intro x y h
    exact (((hR.eqv x y).mpr (QuotientGroup.eq.mp h))).1
  have mult : ∀ a b, q (r a * r b) = q (r (a * b)) := by
    intro a b
    rw [map_mul, qr, qr, qr]
  let ord : LinearOrder (G ⧸ N) :=
    { le := fun x y => R (r x) (r y)
      le_refl := fun _ => aux _ _ rfl
      le_trans := fun _ _ _ => hR.trans _ _ _
      le_antisymm := by
        intro x y hxy hyx
        have he : q (r x) = q (r y) := QuotientGroup.eq.mpr ((hR.eqv _ _).mp ⟨hxy,hyx⟩)
        exact (qr x).symm.trans (he.trans (qr y))
      le_total := fun _ _ => hR.total _ _
      toDecidableLE := Classical.decRel _ }
  refine ⟨ord, ⟨?_⟩, ⟨?_⟩⟩
  · intro g a b h
    exact hR.trans _ _ _ (aux _ _ (mult g a).symm)
      (hR.trans _ _ _ (hR.left _ _ _ h) (aux _ _ (mult g b)))
  · intro g a b h
    exact hR.trans _ _ _ (aux _ _ (mult a g).symm)
      (hR.trans _ _ _ (hR.right _ _ _ h) (aux _ _ (mult b g)))

theorem comap_convex {Y : Type*} [Group Y] [LinearOrder Y] [MulLeftMono Y]
    [MulRightMono Y] (f : G →* Y) (K : Subgroup Y) [K.Normal]
    (hc : Set.OrdConnected (K : Set Y)) :
    Admissible (K.comap f) := by
  let R := fun a b : G => ∃ k ∈ K, f a ≤ f b * k
  refine ⟨inferInstance, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rcases le_total (f a) (f b) with h|h
    · exact Or.inl ⟨1, K.one_mem, by simpa using h⟩
    · exact Or.inr ⟨1, K.one_mem, by simpa using h⟩
  · rintro a b c ⟨u,hu,hab⟩ ⟨v,hv,hbc⟩
    exact ⟨v*u, K.mul_mem hv hu, by rw [← mul_assoc]; exact hab.trans (mul_le_mul_left hbc _)⟩
  · rintro g a b ⟨u,hu,hab⟩
    exact ⟨u, hu, by rw [map_mul, map_mul, mul_assoc]; exact mul_le_mul_right hab _⟩
  · rintro g a b ⟨u,hu,hab⟩
    refine ⟨(f g)⁻¹ * u * f g, ?_, ?_⟩
    · simpa using (Subgroup.Normal.conj_mem (H := K) u hu (f g)⁻¹)
    · rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
      exact mul_le_mul_left hab _
  · intro a b
    change _ ↔ f (a⁻¹ * b) ∈ K
    rw [map_mul, map_inv]
    constructor
    · rintro ⟨⟨u,hu,hab⟩,⟨v,hv,hba⟩⟩
      apply hc.out (K.inv_mem hu) hv
      constructor
      · have h := mul_le_mul_right (mul_le_mul_left hab u⁻¹) (f a)⁻¹
        simpa [mul_assoc] using h
      · have h := mul_le_mul_right hba (f a)⁻¹
        simpa [← mul_assoc] using h
    · intro h
      exact ⟨⟨_, K.inv_mem h, by simp⟩, ⟨_, h, by simp⟩⟩

theorem derived_image {Y : Type*} [Group Y] (f : G →* Y) (hf : Function.Surjective f)
    (n : ℕ) : (Subgroup.derivedSeries G n).map f = Subgroup.derivedSeries Y n := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero, Subgroup.map_top_of_surjective _ hf]
  | succ n ih => rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]

end K1618.MaxQuot

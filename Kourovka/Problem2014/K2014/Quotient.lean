import K2014.Data
import K2014.Transfer

namespace K2014
variable {F : Type} [Group F] {s : ℕ → F} {u : Edge → F}
variable {G : Type} [Group G]

theorem present_quot (r : Raw s u) (q : F →* G) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 1 ↔ x ∈ Subgroup.normalClosure (Set.range (rel s u))) :
    Presented (q ∘ s) (q ∘ u) := by
  have lv := r.laws.push q onto
  refine ⟨lv, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [← map_pow, r.cube]
  · intro e
    have h := (ker (rel s u e)).mpr (Subgroup.subset_normalClosure (Set.mem_range_self e))
    simpa only [rel, map_mul, map_inv, map_pow, cm, mul_inv_eq_one, Function.comp_apply] using h
  · apply top_unique
    intro x hxTop
    clear hxTop
    obtain ⟨w,rfl⟩ := onto x
    have hw : w ∈ Subgroup.closure (Set.range s ∪ Set.range u) := by rw [r.gen]; trivial
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      apply Subgroup.subset_closure
      rcases hx with (⟨i,rfl⟩ | ⟨e,rfl⟩)
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨e,rfl⟩
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
  · intro H _ l a b a3 be
    obtain ⟨φ,hs,hu⟩ := r.lift l a b a3
    have kn : Subgroup.normalClosure (Set.range (rel s u)) ≤ φ.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨e, rfl⟩
      change φ (rel s u e) = 1
      rw [rel, map_mul, map_pow, map_inv, hu, be]
      simp [cm,hs]
    have hk : q.ker ≤ φ.ker := fun x hx => kn ((ker x).mp hx)
    let ψ := q.liftOfRightInverse (Function.surjInv onto) (Function.rightInverse_surjInv onto) ⟨φ,hk⟩
    have hp (x : F) : ψ (q x) = φ x :=
      MonoidHom.liftOfRightInverse_comp_apply q _ (Function.rightInverse_surjInv onto) ⟨φ,hk⟩ x
    exact ⟨ψ,fun i => (hp _).trans (hs i),fun e => (hp _).trans (hu e)⟩

end K2014

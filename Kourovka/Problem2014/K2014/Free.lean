import K2014.Data

namespace K2014

namespace FreeConstruction

private abbrev Words := FreeGroup (ℕ ⊕ Edge)
private def vertex (i : ℕ) : Words := FreeGroup.of (Sum.inl i)
private def edge (e : Edge) : Words := FreeGroup.of (Sum.inr e)

/-- The intersection of kernels of the allowed evaluations. -/
private def relations : Subgroup Words where
  carrier := {w | ∀ {H : Type} [Group H], Laws H → ∀ f : Words →* H,
    (∀ i, f (vertex i) ^ 3 = 1) → f w = 1}
  one_mem' := by
    intro H _ _ f _
    exact map_one f
  mul_mem' := by
    intro x y hx hy H _ l f hf
    rw [map_mul, hx l f hf, hy l f hf, one_mul]
  inv_mem' := by
    intro x hx H _ l f hf
    rw [map_inv, hx l f hf, inv_one]

private instance relationsNormal : relations.Normal where
  conj_mem := by
    intro x hx g H _ l f hf
    rw [map_mul, map_mul, map_inv, hx l f hf, mul_one, mul_inv_cancel]

private abbrev F := Words ⧸ relations
private def q : Words →* F := QuotientGroup.mk' relations

private theorem descend {H : Type} [Group H] (l : Laws H) (f : Words →* H)
    (hf : ∀ i, f (vertex i) ^ 3 = 1) :
    ∃ φ : F →* H, ∀ w, φ (q w) = f w := by
  have hk : relations ≤ f.ker := by
    intro w hw
    exact MonoidHom.mem_ker.mpr (hw l f hf)
  exact ⟨QuotientGroup.lift relations f hk, QuotientGroup.lift_mk' relations hk⟩

/-- Allowed targets separate the quotient even before we know that it satisfies the laws. -/
private theorem separate {x y : F}
    (h : ∀ {H : Type} [Group H], Laws H → ∀ φ : F →* H, φ x = φ y) : x = y := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective relations (x * y⁻¹)
  change q w = x * y⁻¹ at hw
  apply mul_inv_eq_one.mp
  rw [← hw]
  apply (QuotientGroup.eq_one_iff (N := relations) w).mpr
  intro H _ l f hf
  obtain ⟨φ, hφ⟩ := descend l f hf
  rw [← hφ w, hw, map_mul, map_inv, h l φ, mul_inv_cancel]

private theorem evalCm {H : Type} [Group H] (φ : F →* H) (x y : F) :
    φ (cm x y) = cm (φ x) (φ y) := by
  simp only [cm, map_mul, map_inv]

private theorem evalTr {H : Type} [Group H] (φ : F →* H) (x y z : F) :
    φ (tr x y z) = tr (φ x) (φ y) (φ z) := by
  simp only [tr, evalCm]

private theorem quotientLaws : Laws F where
  ninth x := by
    apply separate
    intro H _ l φ
    rw [map_pow, map_one, l.ninth]
  met x y z w := by
    apply separate
    intro H _ l φ
    simp only [map_mul, evalCm]
    exact (l.met _ _ _ _).eq
  cube x y := by
    apply separate
    intro H _ l φ
    simp only [evalCm, map_pow]
    exact l.cube _ _
  cubeCent x y z := by
    apply separate
    intro H _ l φ
    simp only [map_mul, map_pow, evalCm]
    exact (l.cubeCent _ _ _).eq
  cent x y z w := by
    apply separate
    intro H _ l φ
    simp only [map_mul, evalTr]
    exact (l.cent _ _ _ _).eq
  exp x y z := by
    apply separate
    intro H _ l φ
    rw [map_pow, map_one, evalTr, l.exp]
  mul x y z w := by
    apply separate
    intro H _ l φ
    simp only [map_mul, evalTr]
    exact l.mul _ _ _ _
  swap x y z := by
    apply separate
    intro H _ l φ
    simp only [map_inv, evalTr]
    exact l.swap _ _ _
  rot x y z := by
    apply separate
    intro H _ l φ
    simp only [evalTr]
    exact l.rot _ _ _

private theorem rawQuotient : Raw (fun i => q (vertex i)) (fun e => q (edge e)) where
  laws := quotientLaws
  cube i := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (N := relations) _).mpr
    intro H _ l f hf
    rw [map_pow, hf]
  gen := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective relations x
    change q w ∈ _
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | of a =>
      apply Subgroup.subset_closure
      cases a with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr e => exact Or.inr ⟨e, rfl⟩
    | inv_of a ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
    | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  lift := by
    intro H _ l a b ha
    let f := FreeGroup.lift (Sum.elim a b)
    have hv (i : ℕ) : f (vertex i) = a i := by simp [f, vertex]
    have he (e : Edge) : f (edge e) = b e := by simp [f, edge]
    obtain ⟨φ, hφ⟩ := descend l f (fun i => by rw [hv, ha])
    exact ⟨φ, fun i => (hφ _).trans (hv i), fun e => (hφ _).trans (he e)⟩

end FreeConstruction

open FreeConstruction in
theorem raw_exists : ∃ (F : Type) (_ : Group F) (s : ℕ → F) (u : Edge → F), Raw s u :=
  ⟨F, inferInstance, _, _, rawQuotient⟩

end K2014

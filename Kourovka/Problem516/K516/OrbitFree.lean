import K516.OrbitDef

/-! Freeness of a tuple enlarged by elements lying in disjoint free orbits. -/
noncomputable section
namespace K516.Orbit

variable {J Ω I R ι κ : Type} [Group J] [Group I] [Group R] [MulAction J Ω]

abbrev ShiftGroup (J Ω : Type) [Group J] [MulAction J Ω] :=
  SemidirectProduct (FreeGroup Ω) J (shift J Ω)

private abbrev Restricted (Ω : Type) [MulAction J Ω] (f : I →* J) :=
  SemidirectProduct (FreeGroup Ω) I ((shift J Ω).comp f)

/-- An equivariant map on disjoint free orbits, extended by the identity element
    on their complement, gives a homomorphism from the restricted semidirect product. -/
private theorem orbit_section (f : I →* J) (p : κ → Ω)
    (hp : Function.Injective (fun z : I × κ => f z.1 • p z.2)) (a : I →* R) (b : κ → R) :
    ∃ d : Restricted Ω f →* R,
      (∀ i, d (SemidirectProduct.inr i) = a i) ∧
      (∀ k, d (SemidirectProduct.inl (FreeGroup.of (p k))) = b k) ∧
      ∀ o, (¬ ∃ z : I × κ, f z.1 • p z.2 = o) →
        d (SemidirectProduct.inl (FreeGroup.of o)) = 1 := by
  let orbit : I × κ → Ω := fun z => f z.1 • p z.2
  let label : I × κ → R := fun z => MulAut.conj (a z.1) (b z.2)
  let r := Function.extend orbit label (fun _ => 1)
  have hr (i : I) (k : κ) : r (f i • p k) = MulAut.conj (a i) (b k) :=
    hp.extend_apply label (fun _ => 1) (i, k)
  have hout (o : Ω) (ho : ¬ ∃ z, orbit z = o) : r o = 1 :=
    Function.extend_apply' label (fun _ => 1) o ho
  have heq (i : I) (o : Ω) : r (f i • o) = MulAut.conj (a i) (r o) := by
    by_cases ho : ∃ z, orbit z = o
    · obtain ⟨⟨j,k⟩, rfl⟩ := ho
      change r (f i • f j • p k) = MulAut.conj (a i) (r (f j • p k))
      rw [← mul_smul, ← map_mul, hr, hr, map_mul, map_mul]
      rfl
    have ho' : ¬ ∃ z, orbit z = f i • o := by
      rintro ⟨⟨j,k⟩, h⟩
      apply ho
      refine ⟨(i⁻¹ * j,k), ?_⟩
      change f (i⁻¹ * j) • p k = o
      change f j • p k = f i • o at h
      rw [map_mul, map_inv, mul_smul, h, inv_smul_smul]
    rw [hout _ ho', hout _ ho, map_one]
  let m : FreeGroup Ω →* R := FreeGroup.lift r
  have h : ∀ i, m.comp (((shift J Ω).comp f) i).toMonoidHom =
      (MulAut.conj (a i)).toMonoidHom.comp m := by
    intro i
    apply FreeGroup.ext_hom
    intro o
    change m (shift J Ω (f i) (FreeGroup.of o)) = MulAut.conj (a i) (m (FreeGroup.of o))
    simp only [m, shift_of, FreeGroup.lift_apply_of, heq]
  refine ⟨SemidirectProduct.lift m a h, fun i => SemidirectProduct.lift_inr _ _ _ i, ?_, ?_⟩
  · intro k
    rw [SemidirectProduct.lift_inl]
    simpa [m] using hr 1 k
  · intro o ho
    rw [SemidirectProduct.lift_inl]
    simpa [m] using hout o ho

/-- Keep the original generators and add one letter for each distinguished point. -/
def mixed (u : ι → J) (p : κ → Ω) : ι ⊕ κ → ShiftGroup J Ω
  | .inl i => SemidirectProduct.inr (u i)
  | .inr k => SemidirectProduct.inl (FreeGroup.of (p k))

private theorem of_ne_one (o : Ω) : FreeGroup.of o ≠ 1 := by
  intro h
  have hh := congrArg (FreeGroup.lift (fun _ : Ω => Multiplicative.ofAdd (1 : ℤ))) h
  rw [FreeGroup.lift_apply_of, map_one (FreeGroup.lift (fun _ : Ω => Multiplicative.ofAdd (1 : ℤ)))] at hh
  exact one_ne_zero (congrArg Multiplicative.toAdd hh : (1 : ℤ) = 0)

/-- Each chosen point has a free orbit under the old generators, and these
    orbits are pairwise disjoint. A letter in the generated subgroup must be
    indexed by a point on one of these orbits. -/
theorem mixed_free (u : ι → J) (p : κ → Ω)
    (hu : Function.Injective (FreeGroup.lift u))
    (hp : Function.Injective (fun z : FreeGroup ι × κ => FreeGroup.lift u z.1 • p z.2)) :
    Function.Injective (FreeGroup.lift (mixed u p)) ∧
      ∀ o, SemidirectProduct.inl (FreeGroup.of o) ∈ (FreeGroup.lift (mixed u p)).range →
        ∃ z : FreeGroup ι × κ, FreeGroup.lift u z.1 • p z.2 = o := by
  let f := FreeGroup.lift u
  let m : Restricted Ω f →* ShiftGroup J Ω :=
    SemidirectProduct.map (MonoidHom.id _) f (by intro i; rfl)
  have hm : Function.Injective m := by
    intro a b h
    exact SemidirectProduct.ext (congrArg (fun q : ShiftGroup J Ω => q.left) h)
      (hu (congrArg (fun q : ShiftGroup J Ω => q.right) h))
  let tag : ι ⊕ κ → Restricted Ω f :=
    Sum.elim (fun i => SemidirectProduct.inr (FreeGroup.of i))
      (fun k => SemidirectProduct.inl (FreeGroup.of (p k)))
  let l := FreeGroup.lift tag
  have hl : FreeGroup.lift (mixed u p) = m.comp l := by
    apply FreeGroup.ext_hom
    rintro (i | k) <;> simp [mixed, m, l, tag, f]
  obtain ⟨d, hd, he, hz⟩ := orbit_section f p hp
    (FreeGroup.map (Sum.inl : ι → ι ⊕ κ)) (fun k => FreeGroup.of (Sum.inr k))
  have hdl : d.comp l = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (i | k) <;> simp [l, tag, hd, he]
  have hleft : Function.LeftInverse d l := fun w => DFunLike.congr_fun hdl w
  rw [hl]
  refine ⟨hm.comp hleft.injective, ?_⟩
  rintro o ⟨w, hw⟩
  have hw' : l w = SemidirectProduct.inl (FreeGroup.of o) := by
    apply hm
    rw [← MonoidHom.comp_apply, hw]
    simp [m]
  by_contra h
  have hw1 : w = 1 := by rw [← hleft w, hw', hz o h]
  have heq : FreeGroup.of o = 1 := by
    rw [hw1, map_one] at hw'
    exact (congrArg SemidirectProduct.left hw').symm
  exact of_ne_one o heq

end K516.Orbit

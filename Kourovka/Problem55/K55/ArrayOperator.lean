import K55.ArrayLattice

/-! Restricting and projecting a semilinear operator. -/

noncomputable section
namespace K55.ArrayData
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type} [Field K] {R : Subring K} {α : K ≃+* K}
  {V : Type} [AddCommGroup V] [Module K V]

def semiEquiv (P : V ≃+ V) (h : ∀ (a : K) x, P (a • x) = α a • P x) :
    V ≃ₛₗ[(α : K →+* K)] V where
  __ := P
  map_smul' := h

variable [FiniteDimensional K V] {P : V ≃+ V}
  (h : ∀ (a : K) x, P (a • x) = α a • P x)
  {U : Submodule K V} (hu : ∀ x ∈ U, P x ∈ U)

include hu in
/-- In a finite-dimensional space an invertible semilinear operator maps every
invariant subspace onto itself. A strict inclusion would give an infinite descent. -/
lemma map_eq :
    U.map (semiEquiv P h).toLinearMap = U := by
  let f := Submodule.orderIsoMapComap (semiEquiv P h)
  have hle : f U ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hu x hx
  apply le_antisymm hle
  intro x hx
  by_contra hnot
  have hlt : f U < U := lt_of_le_not_ge hle (fun e => hnot (e hx))
  obtain ⟨W,hW,hmin⟩ := wellFounded_lt.has_min {W : Submodule K V | f W < W} ⟨U,hlt⟩
  exact hmin (f W) (f.strictMono hW) hW

def subOp : U ≃+ U :=
  ((semiEquiv P h).ofSubmodules U U (map_eq h hu)).toAddEquiv

lemma subOp_semi (a : K) (x : U) :
    subOp h hu (a • x) = α a • subOp h hu x :=
  Subtype.ext (h a x.val)

lemma subOp_stable {M : Submodule R V} (hm : ∀ x, P x ∈ M ↔ x ∈ M) (x : U) :
    subOp h hu x ∈ subLattice M U ↔ x ∈ subLattice M U :=
  hm x.val

def quotOp : (V ⧸ U) ≃+ (V ⧸ U) :=
  (Submodule.Quotient.equiv U U (semiEquiv P h) (map_eq h hu)).toAddEquiv

lemma quotOp_mk (x : V) : quotOp h hu (U.mkQ x) = U.mkQ (P x) := rfl

lemma quotOp_semi (a : K) (x : V ⧸ U) :
    quotOp h hu (a • x) = α a • quotOp h hu x := by
  obtain ⟨x,rfl⟩ := U.mkQ_surjective x
  rw [← map_smul, quotOp_mk, quotOp_mk, h, map_smul]

lemma quotOp_stable {M : Submodule R V} (hm : ∀ x, P x ∈ M ↔ x ∈ M) (x : V ⧸ U) :
    quotOp h hu x ∈ quotLattice M U ↔ x ∈ quotLattice M U := by
  constructor
  · rintro ⟨y,hy,hey⟩
    refine ⟨P.symm y, (hm _).mp (by simpa using hy), ?_⟩
    apply (quotOp h hu).injective
    change quotOp h hu (U.mkQ (P.symm y)) = quotOp h hu x
    rw [quotOp_mk, P.apply_symm_apply]
    exact hey
  · rintro ⟨y,hy,rfl⟩
    exact ⟨P y,(hm y).mpr hy,rfl⟩

end K55.ArrayData

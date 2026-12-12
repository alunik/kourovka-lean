import K55.Fiber
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Transport on the minimal-prime fibers of a semilinear module. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace K55.Fiber
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem ann_fixed (e : R ≃+* R) (f : M ≃+ M) (he : ∀ r u, f (r • u) = e r • f u) :
    (Module.annihilator R M).comap e = Module.annihilator R M := by
  ext r
  simp only [Ideal.mem_comap, Module.mem_annihilator]
  constructor
  · intro h u
    apply f.injective
    rw [he,h,map_zero]
  · intro h v
    obtain ⟨u, rfl⟩ := f.surjective v
    rw [← he,h,map_zero]

def pull (e : R ≃+* R) (f : M ≃+ M) (he : ∀ r u, f (r • u) = e r • f u)
    (q : Components R M) : Components R M :=
  ⟨q.val.comap e, by
    have h := Ideal.minimalPrimes_comap_of_surjective (f := (e : R →+* R))
      e.surjective q.property
    change q.val.comap e ∈ ((Module.annihilator R M).comap e).minimalPrimes at h
    rw [ann_fixed e f he] at h
    exact h⟩

variable {p q : Components R M} (e : R ≃+* R) (h : p.val = q.val.comap e)

def scalar (p q : Components R M) (e : R ≃+* R) (h : p.val = q.val.comap e) :
    K p ≃+* K q := Ideal.residueFieldRingEquiv (point p).asIdeal (point q).asIdeal e h

lemma scalar_map (r : R) :
    scalar p q e h (algebraMap R (K p) r) = algebraMap R (K q) (e r) :=
  Ideal.ResidueField.map_algebraMap (point p).asIdeal (point q).asIdeal e h r

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

def scalLin : K p ≃ₛₗ[(e : R →+* R)] K q where
  __ := (scalar p q e h).toAddEquiv
  map_smul' r u := by
    change scalar p q e h (r • u) = e r • scalar p q e h u
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,scalar_map]

variable (f : M ≃+ M) (he : ∀ r u, f (r • u) = e r • f u)

def liftLin : M ≃ₛₗ[(e : R →+* R)] M where
  __ := f
  map_smul' := he

def lift (p q : Components R M) (e : R ≃+* R) (h : p.val = q.val.comap e)
    (f : M ≃+ M) (he : ∀ r u, f (r • u) = e r • f u) : V p ≃+ V q :=
  (TensorProduct.congr (scalLin e h) (liftLin e f he)).toAddEquiv

lemma lift_tmul (a : K p) (u : M) :
    lift p q e h f he (a ⊗ₜ[R] u) = scalar p q e h a ⊗ₜ[R] f u := rfl

lemma lift_project (u : M) :
    lift p q e h f he (project p u) = project q (f u) := by
  change lift p q e h f he (1 ⊗ₜ[R] u) = 1 ⊗ₜ[R] f u
  rw [lift_tmul,map_one]

lemma lift_smul (a : K p) (v : V p) :
    lift p q e h f he (a • v) = scalar p q e h a • lift p q e h f he v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul b m =>
    rw [TensorProduct.smul_tmul',lift_tmul,lift_tmul,TensorProduct.smul_tmul',
      smul_eq_mul,smul_eq_mul,map_mul]

end K55.Fiber



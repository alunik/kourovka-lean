import K55.Component
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
set_option autoImplicit false
namespace K55
open Fiber

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {e : Γ →* RingAut R}

theorem Fiber.fraction (p : Components R M) (x : K p) :
    ∃ a b : R, algebraMap R (K p) b ≠ 0 ∧ x = algebraMap R (K p) a / algebraMap R (K p) b := by
  let I := (point p).asIdeal
  obtain ⟨a,b,hb,r⟩ := IsFractionRing.div_surjective (R ⧸ I) x
  have h : algebraMap (R ⧸ I) (K p) b ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (R ⧸ I) (K p))).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a,b,h,r.symm⟩

namespace OrbitImage
variable (p : Components R M) (e : Γ →* RingAut R)

lemma fixed (g : fixes p e) : p.val = p.val.comap (e g.val) := g.property

def scalars : fixes p e →* RingAut (K p) where
  toFun g := scalar p p (e g.val) (fixed p e g)
  map_one' := by
    apply RingEquiv.ext
    intro x
    obtain ⟨a,b,_,rfl⟩ := fraction p x
    change scalar p p _ (fixed p e 1) (algebraMap R (K p) a / algebraMap R (K p) b) = algebraMap R (K p) a / algebraMap R (K p) b
    rw [map_div₀, scalar_map, scalar_map, Subgroup.coe_one, map_one]
    rfl
  map_mul' g l := by
    apply RingEquiv.ext
    intro x
    obtain ⟨a,b,_,rfl⟩ := fraction p x
    change scalar p p _ (fixed p e (g*l)) (_ / _) =
      scalar p p (e g.val) (fixed p e g) (scalar p p (e l.val) (fixed p e l) (_ / _))
    rw [map_div₀, map_div₀, map_div₀, scalar_map, scalar_map, scalar_map,
      scalar_map, scalar_map, scalar_map, Subgroup.coe_mul, map_mul]
    rfl

variable {e} (D : OrbitImage R M e)
def opV (g : fixes p e) : V p ≃+ V p :=
  lift p p (e g.val) (fixed p e g) (D.op _) (D.semi _)

theorem opV_semi (g : fixes p e) (a : K p) (x : V p) :
    D.opV p g (a • x) = scalars p e g a • D.opV p g x :=
  lift_smul _ _ _ _ _ _

theorem opV_apply (g : fixes p e) (a : A) :
    D.opV p g (D.proj p a) = D.proj p (act g.val a) := by
  change lift p p _ (fixed p e g) (D.op g.val) (D.semi g.val) (project p (D.f a)) = project p (D.f _)
  rw [lift_project,D.equiv]

theorem proj_span : Submodule.span (K p) (Set.range (D.proj p)) = ⊤ := by
  rw [← span_image p _ D.spans, ← Set.range_comp]
  rfl

end OrbitImage
end K55



import K126.Action
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K126

def R : Subgroup F := Subgroup.closure {r : F | ∃ w : F, concrete.σ w ≠ 1 ∧ r = w ^ 343}
theorem memR {w : F} (h : concrete.σ w ≠ 1) : w ^ 343 ∈ R :=
  Subgroup.subset_closure (k := {r : F | ∃ w : F, concrete.σ w ≠ 1 ∧ r = w ^ 343}) ⟨w,h,rfl⟩

/-- Edge counts and the additive top corner functionals. -/
structure Detector {G : Type} [Group G] (π : F →* G) where
  d : F → G → k
  finite : ∀ w, (Function.support (d w)).Finite
  at_a : ∀ h, d a h = if h = 1 then 1 else 0
  at_b : ∀ h, d b h = 0
  mul : ∀ v w h, d (v * w) h = d v h + d w ((π v)⁻¹ * h)
  top : ∀ J : Fin 7 → G, ∃ C : F → k,
    (∀ {r t}, r ∈ R → t ∈ R → C (r * t) = C r + C t) ∧
    (∀ w, concrete.σ w ≠ 1 → C (w ^ 343) = ∏ i, d (w ^ 49) (J i))

end K126

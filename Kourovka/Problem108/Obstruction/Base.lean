import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace K108

abbrev V := lp (fun _ : ℕ => ℂ) 2
abbrev K := V ≃ₗᵢ[ℂ] V

/-- The topology of pointwise norm convergence on the unitary group. -/
instance strongTopology : TopologicalSpace K :=
  TopologicalSpace.induced (fun u : K => (u : V → V)) inferInstance

def axis (k : ℕ) (t : ℂ) : V := lp.single 2 k t

def omega (v w : V) : ℝ := (inner ℂ v w).im

end K108

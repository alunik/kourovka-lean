import K1252.Boundary
import K1252.PathEndpoint
import K1252.HollandEscape

/-! Assemble the analytic path and escape bounds, with no hypothesis on the tests
other than locality and acceptance on the finite towers. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace K1252
open Set

theorem boundary : Boundary := by
  apply Path.boundary_of_collision
  intro κ fk nk L P hl hw o r hf
  letI := Fintype.ofFinite κ
  obtain ⟨A,U,ho,hu,hend⟩ := Path.endpoint (ι := κ) Fintype.one_lt_card
    (failures_clopen L P).isOpen hf
  have hne := Path.path_failure A.ctrl A.generic ho hu hend
  obtain ⟨δ,M,hp,hb⟩ := Path.escape_bound A.ctrl hl hw
  exact Path.collision A.ctrl A.generic hne hp hb

theorem direct_finite (ι : Type) [Finite ι] : DirectFinite ι :=
  direct_finite_of_boundary boundary ι

end K1252

#print axioms K1252.boundary
#print axioms K1252.direct_finite

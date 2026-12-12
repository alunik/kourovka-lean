import K1810.Residual
import K1810.Example
import K1810.Wreath

/-! A counterexample to Kourovka 18.10, posed by A. Ballester-Bolinches.
Both preimages of cyclic subgroups have quotients keeping the same base coordinate.
Every quotient of the join in the formation kills that coordinate. -/

set_option autoImplicit false
namespace K1810
open Example

theorem answer : ¬ Question := by
  obtain ⟨T,gt,ft,st,pt⟩ := simple_perfect_exists
  let B : Subgroup (G T) := (factor T ((i,j),(1:T))).map SemidirectProduct.inl
  have hb : B ≤ residual Good (G T) := by
    apply le_residual_of_map
    intro H gh fh f hf hg
    exact wreath_obstruction C (i,j) C_ne C_bad C_move f hf hg
  apply refute_with Good good_formation (U T) (V T) B (kill T)
    (U_sn T) (V_sn T) (UV_top T) hb (B_not_le_kill T)
  · exact (Subgroup.map_mono (residual_le_ker Good (cutX T) (cutX_surj T)
      (good_wreath T Cx Cx_ok))).trans (cutX_ker T)
  · exact (Subgroup.map_mono (residual_le_ker Good (cutY T) (cutY_surj T)
      (good_wreath T Cy Cy_ok))).trans (cutY_ker T)

end K1810

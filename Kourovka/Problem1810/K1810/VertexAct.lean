import K1810.Act
import K1810.Vertex

set_option autoImplicit false
namespace K1810
variable {G : Type} [Group G]

theorem vert_act {I : Subgroup G} (hI : Vert I) (g : G) : Vert (act g I) :=
  (vert_map_iff (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    (by rw [MonoidHom.range_eq_top.mpr (MulAut.conj g).surjective]; exact .top) I).mpr hI

end K1810

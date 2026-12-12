import K2085.Quadratic
import K2085.Tame

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
variable {α : Type}
open Quadratic
open FreeGroup hiding map_inv map_mul map_one

theorem primitive_of_single (w : Word α) (a : α) (h : occ w a = 1) :
    Primitive (mk w) := by
  rw [occ_cnt] at h
  obtain ⟨u,x,v,rfl,rfl⟩ := cnt_split w a (by omega)
  rw [cnt_app, cnt_app, cnt_self] at h
  have hu : cnt u x.1 = 0 := by omega
  have hv : cnt v x.1 = 0 := by omega
  obtain ⟨e,he,hfix⟩ := substitute x (invRev u) (invRev v)
    (by rw [cnt_inv,hu]) (by rw [cnt_inv,hv])
  refine ⟨α,e,x.1,?_⟩
  rw [← mul_mk,← mul_mk,map_mul,map_mul,hfix _ hu,hfix _ hv,he,← inv_mk,← inv_mk]
  group

theorem support [Fintype α] [Nontrivial α] (g : FreeGroup α) (h : Tame g) (a : α) :
    2 ≤ occ g.toWord a := by
  have h0 := Tame.used g h a
  by_contra hlt
  have hp := primitive_of_single g.toWord a (by omega)
  rw [mk_toWord] at hp
  exact h.1 hp

end K2085

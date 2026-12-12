import Obstruction.Base
import Obstruction.Strong
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
namespace K108

/-- The real-centre Heisenberg group of V extended by unitary rotations. -/
@[ext] structure Motion where
  vec : V
  height : ℝ
  rot : K

private theorem omega_neg_self (v : V) : omega (-v) v = 0 := by
  rw [omega, inner_neg_left, Complex.neg_im]
  exact neg_eq_zero.mpr (inner_self_im (𝕜 := ℂ) v)

/-- The imaginary part of the inner product defines the central term.
Its invariance under a unitary gives the cocycle identity. -/
private theorem motion_cocycle (v w z : V) (u : K) :
    omega v (u w) + omega (v + u w) (u z) =
    omega w z + omega v (u (w + z)) := by
  simp only [omega, map_add, inner_add_left, inner_add_right, u.inner_map_map, Complex.add_im]
  exact (add_assoc _ _ _).symm.trans (add_comm _ _)

instance : Group Motion where
  one := ⟨0, 0, 1⟩
  mul g h := ⟨g.vec + g.rot h.vec, g.height + h.height + omega g.vec (g.rot h.vec),
    g.rot * h.rot⟩
  inv g := ⟨-(g.rot⁻¹ g.vec), -g.height, g.rot⁻¹⟩
  mul_assoc g h l := by
    apply Motion.ext
    · change g.vec + g.rot h.vec + g.rot (h.rot l.vec) = g.vec + g.rot (h.vec + h.rot l.vec)
      rw [map_add, add_assoc]
    · change g.height + h.height + omega g.vec (g.rot h.vec) + l.height +
          omega (g.vec + g.rot h.vec) (g.rot (h.rot l.vec)) =
        g.height + (h.height + l.height + omega h.vec (h.rot l.vec)) +
          omega g.vec (g.rot (h.vec + h.rot l.vec))
      rw [add_right_comm (g.height + h.height) _ l.height, add_assoc,
        motion_cocycle g.vec h.vec (h.rot l.vec) g.rot]
      ac_rfl
    · exact mul_assoc g.rot h.rot l.rot
  one_mul g := by
    apply Motion.ext
    · exact zero_add g.vec
    · change 0 + g.height + omega 0 g.vec = g.height
      simp [omega]
    · exact one_mul g.rot
  mul_one g := by
    apply Motion.ext
    · change g.vec + g.rot 0 = g.vec
      simp
    · change g.height + 0 + omega g.vec (g.rot 0) = g.height
      simp [omega]
    · exact mul_one g.rot
  inv_mul_cancel g := by
    apply Motion.ext
    · exact neg_add_cancel (g.rot⁻¹ g.vec)
    · change -g.height + g.height + omega (-(g.rot⁻¹ g.vec)) (g.rot⁻¹ g.vec) = 0
      rw [neg_add_cancel, omega_neg_self, add_zero]
    · exact inv_mul_cancel g.rot

def tr (v : V) : Motion := ⟨v, 0, 1⟩

def cen (a : ℝ) : Motion := ⟨0, a, 1⟩

def spin (u : K) : Motion := ⟨0, 0, u⟩

instance : TopologicalSpace Motion :=
  TopologicalSpace.induced (fun g : Motion => (g.vec, g.height, g.rot)) inferInstance

private theorem continuous_coords : Continuous (fun g : Motion => (g.vec, g.height, g.rot)) :=
  continuous_induced_dom

instance : T2Space Motion := by
  refine T2Space.of_injective_continuous ?_ continuous_coords
  intro g h he
  apply Motion.ext
  · exact congrArg Prod.fst he
  · exact congrArg (fun p : V × ℝ × K => p.2.1) he
  · exact congrArg (fun p : V × ℝ × K => p.2.2) he

private theorem continuous_motion {X : Type*} [TopologicalSpace X] {f : X → Motion}
    (hv : Continuous fun x => (f x).vec) (hs : Continuous fun x => (f x).height)
    (hu : Continuous fun x => (f x).rot) : Continuous f :=
  continuous_induced_rng.mpr (hv.prodMk (hs.prodMk hu))

theorem continuous_tr : Continuous tr :=
  continuous_motion continuous_id continuous_const continuous_const

theorem continuous_spin : Continuous spin :=
  continuous_motion continuous_const continuous_const continuous_id

instance : IsTopologicalGroup Motion where
  continuous_mul := by
    have hg := continuous_coords.comp (continuous_fst (Y := Motion))
    have hh := continuous_coords.comp (continuous_snd (X := Motion))
    have hw := continuous_act.comp (hg.snd.snd.prodMk hh.fst)
    exact continuous_motion (hg.fst.add hw)
      ((hg.snd.fst.add hh.snd.fst).add (Complex.continuous_im.comp (hg.fst.inner hw)))
      (hg.snd.snd.mul hh.snd.snd)
  continuous_inv := by
    have hi := continuous_coords.snd.snd.inv
    exact continuous_motion (continuous_act.comp (hi.prodMk continuous_coords.fst)).neg
      continuous_coords.snd.fst.neg hi

end K108

import Amberg.Actions
import Amberg.Extension
import Mathlib.Tactic.LinearCombination

/-! The two crossing identities and the concrete group. -/
noncomputable section
namespace Amberg

lemma XY (u : U) (v : V) (w : W) :
    X u (Y v w) * K u v = K u v * Y v (X u w) := by
  apply W.ext
  · simp [X,Y,K,add_comm]
  · simp [X,Y,K,add_comm]
  · simp [X,Y,K,add_comm]
  · simp [X,Y,K,add_comm]
  · simp only [W.c_mul, X, Y, K, LinearMap.add_apply, LinearMap.sub_apply, r_apply, f_apply]
    rw [Ω_skew w.a w.b, Ω_left]
    have hh := halve (R (z u v) w.a + Q (z u v) w.b)
    linear_combination -hh

lemma K_add_left (u x : U) (v : V) : K (u+x) v = X u (K x v) * K u v := by
  apply W.ext
  · simp [X,K, add_comm]
  · simp [X,K, add_comm]
  · apply LinearMap.ext
    intro y
    simp only [X,K,W.s_mul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul, f_apply, map_add]
    rw [Q_symm x u v y]
    linear_combination -Q (z u y) (z x v) * two_half
  · apply LinearMap.ext
    intro i
    simp [X,K,smul_eq_mul]
    ring
  · simp only [X,K,W.c_mul,LinearMap.smul_apply,smul_eq_mul,r_apply,Ω_diag]
    simp only [R, LinearMap.add_apply, D_z, P_skew (z x v) (z u v)]
    ring

lemma K_add_right (u : U) (v y : V) : K u (v+y) = K u v * Y v (K u y) := by
  apply W.ext
  · simp [Y,K]
  · simp [Y,K]
  · apply LinearMap.ext
    intro j
    simp [Y,K,smul_eq_mul]
    ring
  · apply LinearMap.ext
    intro i
    simp only [Y,K,W.t_mul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      r_apply, map_add]
    rw [R_symm y v u i]
    linear_combination R (z i v) (z u y) * two_half
  · simp only [Y,K,W.c_mul,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,f_apply,Ω_diag]
    simp only [Q, LinearMap.sub_apply, D_z, P_skew (z u y) (z u v)]
    ring

def crossing : Crossing W U V :=
  ⟨X,Y,K,X_zero,Y_zero,X_add,Y_add,X_one,Y_one,X_mul,Y_mul,K_zero_left,K_zero_right,
    XY,K_add_left,K_add_right⟩

abbrev G := ExtG crossing

@[simp] lemma one_w : (1 : G).w = 1 := rfl
@[simp] lemma one_v : (1 : G).v = 0 := rfl
@[simp] lemma one_u : (1 : G).u = 0 := rfl
@[simp] lemma mul_w (g h : G) :
    (g*h).w = g.w * Y g.v (X g.u h.w) * Y g.v (K g.u h.v) := rfl
@[simp] lemma mul_v (g h : G) : (g*h).v = g.v + h.v := rfl
@[simp] lemma mul_u (g h : G) : (g*h).u = g.u + h.u := rfl

end Amberg

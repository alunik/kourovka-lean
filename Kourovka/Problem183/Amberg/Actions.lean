import Amberg.Pairings
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The central extension W, the two actions and their crossing term. -/
noncomputable section
namespace Amberg

def R := P + D
def Q := D - P
def half : F := 3

lemma two_half : 2 * half = 1 := by decide
lemma halve (a : F) : half * (2 * a) = a := by
  rw [← mul_assoc, mul_comm half, two_half, one_mul]

lemma P_skew (a b : T) : P a b = -P b a := by
  simp only [P_apply]
  ring

lemma Q_skew (a b : T) : Q a b = -Q b a := by
  simp only [Q, LinearMap.sub_apply]
  rw [P_skew a b, D_skew a b]
  ring

@[simp] lemma P_self (a : T) : P a a = 0 := by rw [P_apply]; ring

lemma Q_symm (u x : U) (v y : V) : Q (z u y) (z x v) = Q (z x y) (z u v) := by
  simp only [Q, LinearMap.sub_apply, D_z]
  rw [P_skew (z u v) (z x y), P_skew (z u y) (z x v)]
  ring

lemma R_symm (v y : V) (u x : U) : R (z x v) (z u y) = R (z x y) (z u v) := by
  simp only [R, LinearMap.add_apply, D_z]
  ring

@[simp] lemma Q_same (u x : U) (v : V) : Q (z u v) (z x v) = 0 := by
  simp only [Q, LinearMap.sub_apply, D_z, sub_self]

@[simp] lemma R_same (u : U) (v y : V) : R (z u v) (z u y) = 0 := by
  simp only [R, LinearMap.add_apply, D_z]
  rw [P_skew (z u v) (z u y), neg_add_cancel]

def Ω (a b a' b' : T) : F := 2 * P a a' + Q a b' + Q b a'

lemma Ω_skew (a b a' b' : T) : Ω a b a' b' = - Ω a' b' a b := by
  unfold Ω
  rw [P_skew a a', Q_skew a b', Q_skew b a']
  ring

@[simp] lemma Ω_self (a b : T) : Ω a b a b = 0 := by
  unfold Ω
  rw [P_self, Q_skew b a]
  ring

lemma Ω_diag (a b : T) : Ω a a b b = 2 * D a b := by
  simp only [Ω, Q, LinearMap.sub_apply]
  ring

lemma Ω_left (d a b : T) : Ω d d a b = R d a + Q d b := by
  simp only [Ω, Q, R, LinearMap.add_apply, LinearMap.sub_apply]
  ring

@[ext] structure W where
  a : T
  b : T
  s : V →ₗ[F] F
  t : U →ₗ[F] F
  c : F

namespace W
instance : One W := ⟨⟨0,0,0,0,0⟩⟩
instance : Mul W := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.s + y.s, x.t + y.t,
  x.c + y.c + half * Ω x.a x.b y.a y.b⟩⟩
instance : Inv W := ⟨fun x => ⟨-x.a,-x.b,-x.s,-x.t,-x.c⟩⟩

@[simp] lemma a_one : (1 : W).a = 0 := rfl
@[simp] lemma b_one : (1 : W).b = 0 := rfl
@[simp] lemma s_one : (1 : W).s = 0 := rfl
@[simp] lemma t_one : (1 : W).t = 0 := rfl
@[simp] lemma c_one : (1 : W).c = 0 := rfl
@[simp] lemma a_mul (x y : W) : (x*y).a = x.a + y.a := rfl
@[simp] lemma b_mul (x y : W) : (x*y).b = x.b + y.b := rfl
@[simp] lemma s_mul (x y : W) : (x*y).s = x.s + y.s := rfl
@[simp] lemma t_mul (x y : W) : (x*y).t = x.t + y.t := rfl
@[simp] lemma c_mul (x y : W) : (x*y).c = x.c + y.c + half * Ω x.a x.b y.a y.b := rfl

instance : Group W where
  mul_assoc x y w := by
    apply W.ext <;> simp [Ω, add_assoc]; ring
  one_mul x := by apply W.ext <;> simp [Ω]
  mul_one x := by apply W.ext <;> simp [Ω]
  inv_mul_cancel x := by
    change (⟨-x.a,-x.b,-x.s,-x.t,-x.c⟩ : W) * x = 1
    apply W.ext
    · exact neg_add_cancel x.a
    · exact neg_add_cancel x.b
    · exact neg_add_cancel x.s
    · exact neg_add_cancel x.t
    · change -x.c + x.c + half * Ω (-x.a) (-x.b) x.a x.b = 0
      rw [neg_add_cancel, zero_add, Ω, map_neg P, map_neg Q, map_neg Q, LinearMap.neg_apply,
        LinearMap.neg_apply, LinearMap.neg_apply, P_self, Q_skew x.b x.a]
      ring

lemma commute_iff (x y : W) : x * y = y * x ↔ Ω x.a x.b y.a y.b = 0 := by
  constructor
  · intro e
    have h := congrArg W.c e
    simp only [c_mul, Ω_skew y.a y.b x.a x.b, add_comm y.c x.c, add_right_inj] at h
    calc
      _ = half * (2 * Ω x.a x.b y.a y.b) := (halve _).symm
      _ = half * Ω x.a x.b y.a y.b + half * Ω x.a x.b y.a y.b := by ring
      _ = 0 := by linear_combination h
  · intro e
    apply W.ext <;> simp [Ω_skew y.a y.b x.a x.b, e, add_comm]
end W

def f (u : U) (b : T) : V →ₗ[F] F := (Q.flip b).comp (z u)
def r (v : V) (a : T) : U →ₗ[F] F := (R.flip a).comp (z.flip v)
@[simp] lemma f_apply (u : U) (b : T) (v : V) : f u b v = Q (z u v) b := rfl
@[simp] lemma r_apply (v : V) (a : T) (u : U) : r v a u = R (z u v) a := rfl

def X (u : U) (w : W) : W := ⟨w.a,w.b,w.s - f u w.b,w.t,w.c + w.t u⟩
def Y (v : V) (w : W) : W := ⟨w.a,w.b,w.s,w.t + r v w.a,w.c + w.s v⟩
def K (u : U) (v : V) : W :=
  ⟨z u v,z u v,-(half • f u (z u v)),half • r v (z u v),0⟩

lemma X_zero (w : W) : X 0 w = w := by ext <;> simp [X]
lemma Y_zero (w : W) : Y 0 w = w := by ext <;> simp [Y]
lemma X_one (u : U) : X u 1 = 1 := by ext <;> simp [X]
lemma Y_one (v : V) : Y v 1 = 1 := by ext <;> simp [Y]
lemma X_add (u x : U) (w : W) : X (u+x) w = X u (X x w) := by
  ext <;> simp [X] <;> ring
lemma Y_add (v y : V) (w : W) : Y (v+y) w = Y v (Y y w) := by
  ext <;> simp [Y] <;> ring
lemma X_mul (u : U) (a b : W) : X u (a*b) = X u a * X u b := by
  ext <;> simp [X] <;> ring
lemma Y_mul (v : V) (a b : W) : Y v (a*b) = Y v a * Y v b := by
  ext <;> simp [Y] <;> ring
@[simp] lemma K_zero_left (v : V) : K 0 v = 1 := by ext <;> simp [K]
@[simp] lemma K_zero_right (u : U) : K u 0 = 1 := by ext <;> simp [K]
end Amberg

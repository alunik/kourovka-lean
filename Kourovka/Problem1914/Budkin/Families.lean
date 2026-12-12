import Budkin.Base
import Budkin.QV

/-! All ordered pairs are retained as coordinates. On an edge only the first
coordinate and the central coordinate of the triangle are used. -/
namespace Budkin

variable {n : ℕ}

def shift (c : C) (i : J n) : J n := (i.1 + c, i.2)

theorem adj_shift (c : C) (i j : J n) : adj (shift c i) (shift c j) ↔ adj i j := by
  simp [adj, shift, Prod.ext_iff, add_right_comm _ c 1]

def weight (x : J n → F) (c : C) := ∑ t, x (c,t)

set_option synthInstance.maxSize 4096 in
@[ext] structure K (n : ℕ) where
  v : C → E
  x : J n → F
  z : J n → J n → F
  t : C
  deriving Fintype

namespace K
instance : One (K n) where one := ⟨0,0,0,0⟩
instance : Mul (K n) where
  mul a b := ⟨fun c => a.v c + α (weight a.x c) * b.v (c-a.t),
    fun i => a.x i + b.x (shift (-a.t) i),
    fun i j => a.z i j + b.z (shift (-a.t) i) (shift (-a.t) j) +
      a.x i * (if adj i j then 0 else b.x (shift (-a.t) j)), a.t + b.t⟩
instance : Inv (K n) where
  inv a := ⟨fun c => -(α (-(weight a.x (c+a.t))) * a.v (c+a.t)),
    fun i => -a.x (shift a.t i),
    fun i j => -a.z (shift a.t i) (shift a.t j) +
      a.x (shift a.t i) * (if adj i j then 0 else a.x (shift a.t j)), -a.t⟩

@[simp] theorem mul_v (a b : K n) (c : C) :
    (a*b).v c = a.v c + α (weight a.x c) * b.v (c-a.t) := rfl
@[simp] theorem mul_x (a b : K n) (i : J n) :
    (a*b).x i = a.x i + b.x (shift (-a.t) i) := rfl
@[simp] theorem mul_z (a b : K n) (i j : J n) :
    (a*b).z i j = a.z i j + b.z (shift (-a.t) i) (shift (-a.t) j) +
      a.x i * (if adj i j then 0 else b.x (shift (-a.t) j)) := rfl
@[simp] theorem mul_t (a b : K n) : (a*b).t = a.t + b.t := rfl
@[simp] theorem one_v : (1 : K n).v = 0 := rfl
@[simp] theorem one_x : (1 : K n).x = 0 := rfl
@[simp] theorem one_z : (1 : K n).z = 0 := rfl
@[simp] theorem one_t : (1 : K n).t = 0 := rfl

def pack (i j : J n) (a : K n) : G :=
  ⟨a.v, weight a.x, fun c => ⟨a.x (shift c i),
    if adj i j then 0 else a.x (shift c j), a.z (shift c i) (shift c j)⟩, a.t⟩

theorem joint (a b : K n) (h : ∀ i j, pack i j a = pack i j b) : a = b := by
  apply K.ext
  · exact congrArg G.v (h 0 0)
  · funext i
    simpa [pack, shift] using congrArg (fun g : G => (g.h 0).x) (h i i)
  · funext i j
    simpa [pack, shift] using congrArg (fun g : G => (g.h 0).z) (h i j)
  · exact congrArg G.t (h 0 0)

@[simp] theorem pack_one (i j : J n) : pack i j 1 = 1 := by
  apply G.ext
  · rfl
  · funext; simp [pack, weight]
  · funext c; apply H.ext <;> simp [pack]
  · rfl

@[simp] theorem pack_mul (i j : J n) (a b : K n) :
    pack i j (a*b) = pack i j a * pack i j b := by
  apply G.ext
  · rfl
  · funext c; simp [pack,weight,shift,sub_eq_add_neg,Finset.sum_add_distrib]
  · funext c
    have s (i : J n) : shift (-a.t) (shift c i) = shift (c-a.t) i := by
      simp [shift, sub_eq_add_neg, add_assoc]
    apply H.ext <;> simp [pack,adj_shift,s]
    split <;> simp
  · rfl

@[simp] theorem pack_inv (i j : J n) (a : K n) :
    pack i j (a⁻¹) = (pack i j a)⁻¹ := by
  have iv (g : G) : g⁻¹ = G.mk (fun c => -(α (-g.u (c+g.t)) * g.v (c+g.t)))
    (fun c => -g.u (c+g.t)) (fun c => (g.h (c+g.t))⁻¹) (-g.t) := rfl
  have ih (h : H) : h⁻¹ = H.mk (-h.x) (-h.y) (-h.z + h.x*h.y) := rfl
  have ik : a⁻¹ = K.mk (fun c => -(α (-(weight a.x (c+a.t))) * a.v (c+a.t)))
    (fun i => -a.x (shift a.t i)) (fun i j => -a.z (shift a.t i) (shift a.t j) +
      a.x (shift a.t i) * (if adj i j then 0 else a.x (shift a.t j))) (-a.t) := rfl
  rw [ik,iv]
  apply G.ext
  · rfl
  · funext c; simp [pack,weight,shift,Finset.sum_neg_distrib]
  · funext c
    have s (i : J n) : shift a.t (shift c i) = shift (c+a.t) i := by simp [shift,add_assoc]
    apply H.ext <;> simp [pack,ih,adj_shift,s]
    split <;> simp
  · rfl

instance : Group (K n) where
  mul_assoc a b d := joint _ _ fun i j => by simp [mul_assoc]
  one_mul a := joint _ _ fun i j => by simp
  mul_one a := joint _ _ fun i j => by simp
  inv_mul_cancel a := joint _ _ fun i j => by simp

def project (i j : J n) : K n →* G where
  toFun := pack i j
  map_one' := pack_one i j
  map_mul' := pack_mul i j

theorem member (n : ℕ) : GrpCat.of (K n) ∈ q {GrpCat.of G} := by
  apply q_sep (A := K n)
  intro x hx
  by_contra hn
  apply hx
  apply joint
  intro i j
  rw [pack_one]
  by_contra h
  exact hn ⟨GrpCat.of G, rfl, project i j, h⟩

end K
end Budkin

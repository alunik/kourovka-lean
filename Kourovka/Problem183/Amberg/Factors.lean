import Amberg.Concrete
import Mathlib.GroupTheory.Index
import Mathlib.Basic.Finite.Prod

/-! The two factors and their centres. -/
noncomputable section
namespace Amberg

def left (u : U) (a : T) (s : V →ₗ[F] F) (c : F) : G :=
  ⟨⟨a,0,s,0,c⟩,0,u⟩
def right (v : V) (b : T) (t : U →ₗ[F] F) : G :=
  ⟨⟨0,b,0,t,0⟩,v,0⟩

@[simp] lemma f_zero (u : U) : f u 0 = 0 := by ext; simp
@[simp] lemma r_zero (v : V) : r v 0 = 0 := by ext; simp

lemma left_mul (u x : U) (a a' : T) (s s' : V →ₗ[F] F) (c c' : F) :
    left u a s c * left x a' s' c' =
      left (u+x) (a+a') (s+s') (c+c'+P a a') := by
  apply ExtG.ext
  · apply W.ext <;> simp [left,Y_zero,X,Ω,halve]
  · simp [left]
  · simp [left]

lemma right_mul (v y : V) (b b' : T) (t t' : U →ₗ[F] F) :
    right v b t * right y b' t' = right (v+y) (b+b') (t+t') := by
  apply ExtG.ext
  · apply W.ext <;> simp [right,X_zero,Y,Ω]
  · simp [right]
  · simp [right]

lemma left_inv (u : U) (a : T) (s : V →ₗ[F] F) (c : F) :
    (left u a s c)⁻¹ = left (-u) (-a) (-s) (-c) := by
  apply inv_eq_of_mul_eq_one_right
  have e : a + -a = (0 : T) := add_neg_cancel a
  have hp : P a (-a) = -P a a := map_neg (P a) a
  rw [left_mul, e, hp, P_self, neg_zero, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero]
  rfl

lemma right_inv (v : V) (b : T) (t : U →ₗ[F] F) :
    (right v b t)⁻¹ = right (-v) (-b) (-t) := by
  apply inv_eq_of_mul_eq_one_right
  have e : b + -b = (0 : T) := add_neg_cancel b
  rw [right_mul, e, add_neg_cancel, add_neg_cancel]
  rfl

def A : Subgroup G where
  carrier := {g | ∃ u a s c, left u a s c = g}
  one_mem' := ⟨0,0,0,0,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,a,s,c,rfl⟩ ⟨x,b,t,d,rfl⟩
    exact ⟨_,_,_,_,(left_mul u x a b s t c d).symm⟩
  inv_mem' := by
    rintro _ ⟨u,a,s,c,rfl⟩
    exact ⟨_,_,_,_,(left_inv u a s c).symm⟩

def B : Subgroup G where
  carrier := {g | ∃ v b t, right v b t = g}
  one_mem' := ⟨0,0,0,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,b,t,rfl⟩ ⟨y,a,s,rfl⟩
    exact ⟨_,_,_,(right_mul v y b a t s).symm⟩
  inv_mem' := by
    rintro _ ⟨v,b,t,rfl⟩
    exact ⟨_,_,_,(right_inv v b t).symm⟩

def coord : A →* Multiplicative (F × F) where
  toFun g := Multiplicative.ofAdd (L g.val.w.a)
  map_one' := by change Multiplicative.ofAdd (L (0 : T)) = 1; rw [map_zero]; rfl
  map_mul' := by
    rintro ⟨_,u,a,s,c,rfl⟩ ⟨_,x,b,t,d,rfl⟩
    simp only [Subgroup.coe_mul, left_mul]
    change Multiplicative.ofAdd (L (a+b)) = _
    rw [map_add]
    rfl

theorem A_center : (Subgroup.center A).FiniteIndex := by
  have : Finite coord.range := Finite.of_injective
    (fun m : coord.range => (Multiplicative.toAdd m.val : F × F))
    (fun _ _ e => Subtype.ext (congrArg Multiplicative.ofAdd e))
  have := Subgroup.finiteIndex_ker coord
  apply Subgroup.finiteIndex_of_le (H := coord.ker)
  rintro ⟨_,u,a,s,c,rfl⟩ h
  have ha : L a = 0 := congrArg Multiplicative.toAdd (show coord _ = 1 from h)
  apply Subgroup.mem_center_iff.mpr
  rintro ⟨_,x,b,t,d,rfl⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul, left_mul, P_apply, ha]
  simp [add_comm]

theorem B_center : (Subgroup.center B).FiniteIndex := by
  apply Subgroup.finiteIndex_of_le (H := ⊤)
  rintro ⟨_,v,b,t,rfl⟩ _
  apply Subgroup.mem_center_iff.mpr
  rintro ⟨_,y,a,s,rfl⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul, right_mul, add_comm]

theorem factorization (g : G) : ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  obtain ⟨⟨a₀,b₀,s₀,t₀,c₀⟩,v,u⟩ := g
  let d := z u v
  let a := a₀ - d
  let b := b₀ - d
  let s := s₀ + f u b + half • f u d
  let t := t₀ - half • r v d
  let c := c₀ - t u - half * Ω a 0 0 b - half * Ω (a+0) (0+b) d d
  refine ⟨left u a s c, ⟨u,a,s,c,rfl⟩, right v b t, ⟨v,b,t,rfl⟩, ?_⟩
  apply ExtG.ext
  · apply W.ext
    · simp [left,right,Y_zero,X,K,a,d]
    · simp [left,right,Y_zero,X,K,b,d]
    · simp [left,right,Y_zero,X,K,s,d]; abel
    · simp [left,right,Y_zero,X,K,t,d]
    · simp [left,right,Y_zero,X,K,c,d]; ring
  · simp [left,right]
  · simp [left,right]
end Amberg

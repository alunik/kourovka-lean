import Mathlib
noncomputable section
namespace K1618
variable {G : Type} [Group G]

def RelConvex (N : Subgroup G) : Prop :=
  ∃ (_ : LinearOrder G), MulLeftMono G ∧ MulRightMono G ∧ Set.OrdConnected (N : Set G)

def Answer (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Group K), (∃ a b : K, Subgroup.closure {a,b} = ⊤) ∧
    Subgroup.derivedSeries K n = ⊥ ∧ Subgroup.derivedSeries K (n-1) ≠ ⊥ ∧
    ∃! N : Subgroup K, N ≠ ⊥ ∧ N ≠ ⊤ ∧ N.Normal ∧ RelConvex N

def doubleConj (s x : G) := x * (s * x * s⁻¹)

structure ShiftResult (m : ℕ) (h t T : G) : Prop where
  ne : h ≠ 1
  gen : Subgroup.closure {h,t} = ⊤
  upper : Subgroup.derivedSeries G (m+2) = ⊥
  witness : (doubleConj (t*h*t⁻¹))^[m+2] h ∈ Subgroup.derivedSeries G (m+1)
  grow : let s := t*h*t⁻¹
         let v := doubleConj s h
         T*v*T⁻¹ = doubleConj s v * v
end K1618

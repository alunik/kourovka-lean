import K914.Primary
import Mathlib.GroupTheory.Commutator.Basic

/-! Group-valued interface for projected coordinate arguments. -/
set_option autoImplicit false
namespace K914
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- Membership in the kernel of the action on the opposite block of B. -/
def PairKer (π : Set ℕ) (A B : Subgroup G) (a : G) : Prop :=
  a ∈ A ∧ PiElem π a ∧ ∀ b ∈ B, PiElem π ⁅a,b⁆

/-- Consequences of a faithful chart used in the joint kernel argument. -/
structure PairLaws (A B : Subgroup G) : Prop where
  comm_pi {π : Set ℕ} {a b : G} (ha : a ∈ A) (hb : b ∈ B)
    (hpa : PiElem π a) (hpb : PiElem π b) : PiElem π ⁅a,b⁆
  opposite {π σ : Set ℕ} {a b : G} (ha : PairKer π A B a)
    (hb : PairKer σ B A b) (hd : Disjoint π σ) : Commute a b
  disp (π : Set ℕ) {a b a' b' : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b') :
    PairKer π A B (primary π (a⁻¹*a'))
  swap_iff {π : Set ℕ} {a b a' b' : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b') :
    PiElem π ⁅a,b⁆ ↔ PiElem π (a⁻¹*a')
  swap_right_iff {π : Set ℕ} {a b a' b' : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b') :
    PiElem π ⁅a,b⁆ ↔ PiElem π (b*b'⁻¹)
  fixed_disp {π : Set ℕ} {a b a' b' : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b') (hpb : PiElem π b)
    (hfix : PiElem π ⁅a⁻¹*a', b⁆) : PiElem π (a⁻¹*a')
  comm_ratio {a b a' b' z z' w : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b')
    (hz : z ∈ A) (hz' : z' ∈ A) (hw : w ∈ B) (ht : b*z = z'*w)
    (he : a⁻¹*z = a'⁻¹*z') : Commute (a⁻¹*z) b
  ratio_pi {π : Set ℕ} {a b a' b' z z' w : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b')
    (hz : z ∈ A) (hz' : z' ∈ A) (hw : w ∈ B) (ht : b*z = z'*w)
    (hpb : PiElem π b) (hd : PiElem π (a⁻¹*z)) : PiElem π (a'⁻¹*z')
  twist {π : Set ℕ} {a b a' b' z z' w e : G} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (hs : b*a = a'*b')
    (hz : z ∈ A) (hz' : z' ∈ A) (hw : w ∈ B) (ht : b*z = z'*w)
    (hd : PiElem π (a⁻¹*z)) (he : e ∈ B) (hpe : PiElem π e) :
    PiElem π ⁅a'⁻¹*z',e⁆
  comm_congr {π : Set ℕ} {a z b : G} (ha : a ∈ A) (hz : z ∈ A) (hb : b ∈ B)
    (hpb : PiElem π b) (hd : PiElem π (a⁻¹*z)) :
    PiElem π ⁅a,b⁆ ↔ PiElem π ⁅z,b⁆
  ker_mul {π : Set ℕ} {a z : G} (ha : PairKer π A B a) (hz : PairKer π A B z) :
    PairKer π A B (a*z)
  ker_inv {π : Set ℕ} {a : G} (ha : PairKer π A B a) : PairKer π A B a⁻¹

end K914


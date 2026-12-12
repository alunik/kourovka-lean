import K1939.Defs

/-! The two metacyclic complements and their small action tables. -/
set_option autoImplicit false
open scoped commutatorElement
namespace K1939.Example

abbrev k := ZMod 5
abbrev I := ZMod 4
abbrev J := ZMod 2
abbrev C := Multiplicative I

class Parity (M : Type) [AddCommGroup M] where
  bit : M → Bool
  zero : bit 0 = false
  add : ∀ x y, bit (x + y) = (bit x ^^ bit y)
  neg : ∀ x, bit (-x) = bit x

instance : Parity I where
  bit x := x.val % 2 == 1
  zero := by decide
  add := by decide
  neg := by decide

instance : Parity J where
  bit x := x == 1
  zero := by decide
  add := by decide
  neg := by decide

open Parity

def sign (s : Bool) (i : I) : I := if s then -i else i

@[ext] structure P (M : Type) where
  i : I
  j : M
  deriving DecidableEq, Fintype

abbrev B := P I
abbrev D := P J

section
variable {M : Type} [AddCommGroup M] [Parity M]

instance : Group (P M) where
  mul x y := ⟨x.i + sign (bit x.j) y.i, x.j+y.j⟩
  one := ⟨0,0⟩
  inv x := ⟨sign (bit x.j) (-x.i), -x.j⟩
  mul_assoc x y z := by
    apply P.ext
    · change x.i + sign (bit x.j) y.i + sign (bit (x.j+y.j)) z.i =
        x.i + sign (bit x.j) (y.i + sign (bit y.j) z.i)
      rw [Parity.add]; cases bit x.j <;> cases bit y.j <;> simp [sign] <;> abel
    · exact add_assoc _ _ _
  one_mul x := by
    apply P.ext
    · change 0 + sign (bit (0:M)) x.i = _
      simp [sign,Parity.zero]
    · exact zero_add _
  mul_one x := by
    apply P.ext
    · change x.i + sign (bit x.j) 0 = _
      simp [sign]
    · exact add_zero _
  inv_mul_cancel x := by
    apply P.ext
    · change sign (bit x.j) (-x.i) + sign (bit (-x.j)) x.i = 0
      rw [Parity.neg]; cases bit x.j <;> simp [sign]
    · exact neg_add_cancel _
end

def toD : B →* D where
  toFun b := ⟨b.i, if bit b.j then 1 else 0⟩
  map_one' := by decide
  map_mul' := by decide

def toC : B →* C where
  toFun b := Multiplicative.ofAdd b.j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem joint_inj (b : B) (hd : toD b = 1) (hc : toC b = 1) : b = 1 :=
  P.ext (congrArg (fun d : D => d.i) hd) (congrArg (fun c : C => c.toAdd) hc)

theorem card_D : Nat.card D = 2 ^ 3 := by
  let e : D ≃ I × J := ⟨fun x => (x.i,x.j), fun x => ⟨x.1,x.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]
  simp [I,J,Nat.card_eq_fintype_card,ZMod.card]

theorem D_pairs : ∀ a b : D, Commute a b ∨ a ^ 2 = 1 ∨ b ^ 2 = 1 := by
  change ∀ a b : D, a * b = b * a ∨ a ^ 2 = 1 ∨ b ^ 2 = 1
  decide

def invisible (b : B) : Prop := b = 1 ∨ b = ⟨2,2⟩
instance (b : B) : Decidable (invisible b) := by unfold invisible; infer_instance

theorem fourth_B : ∀ b : B, b ^ 4 = 1 := by decide
theorem pairs_B : ∀ b c : B, invisible ⁅b,c⁆ ∨
    (invisible (⁅b,c⁆ * (b ^ 2)⁻¹) ∧ invisible (⁅b,c⁆ * (c ^ 2)⁻¹)) := by
  decide

end K1939.Example

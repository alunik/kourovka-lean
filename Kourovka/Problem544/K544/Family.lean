import K544.Wreath
import K544.Statement

namespace K544

/-- Marker i is a law. -/
def Silent (H : Type) [Group H] (i : ℕ) : Prop := ∀ x : H, Hit i x → x = 1

/-- Admissible acting groups. This slightly enlarges the generating family in the paper:
only the listed properties of the finite products are used. -/
structure Allowed (H : Type) [Group H] : Prop where
  exp : ∀ x : H, x ^ 16 = 1
  sq : ∀ {i : ℕ} {x : H}, 0 < i → Hit i x → x*x = 1
  comm : ∀ {i j : ℕ} {x y : H}, 0 < i → 0 < j → Hit i x → Hit j y → x*y = y*x
  pair : ∀ n : ℕ, Silent H (2*n+1) ∨ Silent H (2*n+2)
  bound : ∃ m : ℕ, ∀ i : ℕ, m < i → Silent H i

def parcel : Set Word := {w | ∀ (H : Type) [Group H], Allowed H → Law (wreath H).G w}

theorem parcel_closed : IsTheory parcel := by
  intro w h H _ hH
  exact h _ (fun _ h' => h' H hH)

/-- All substitutions of the commutation law for marker i. -/
def Mute (U : Set Word) (i : ℕ) : Prop :=
  ∀ (a w : Word), Hit i w → cmt (a ^ 16) w ∈ U

def Supply : Prop := ∀ k : ℕ, 0 < k → ∃ (K : Type) (_ : Group K), Detect k K

end K544

import Mathlib

/-! # Zaitsev's question, Kourovka Notebook 9.14
Orders and local finiteness with a specified set of permitted primes.
-/

set_option autoImplicit false
namespace K914
universe u

def PiElem (π : Set ℕ) {G : Type u} [Group G] (x : G) : Prop :=
  IsOfFinOrder x ∧ ∀ p : ℕ, p.Prime → p ∣ orderOf x → p ∈ π

def LocalPi (π : Set ℕ) {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ s : Set G, s.Finite → s ⊆ H →
    Finite (Subgroup.closure s) ∧ ∀ x ∈ Subgroup.closure s, PiElem π x

end K914

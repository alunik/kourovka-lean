import Mathlib
namespace K1484.Quantum
namespace Weights

abbrev L := ℤ ×ₗ ℤ ×ₗ ℤ

/-- A tie-breaker by both exponents makes the order strict on distinct monomials. -/
def key (w : ℤ × ℤ →+ ℤ) (p : ℤ × ℤ) : L := toLex (w p, toLex p)

theorem key_inj (w : ℤ × ℤ →+ ℤ) : Function.Injective (key w) := by
  intro p q h
  exact toLex.injective (congrArg Prod.snd (toLex.injective h))

theorem key_add (w : ℤ × ℤ →+ ℤ) (p q : ℤ × ℤ) :
    key w (p + q) = key w p + key w q := by
  unfold key
  rw [map_add, toLex_add]
  rfl

theorem le_of_key_le {w : ℤ × ℤ →+ ℤ} {p q : ℤ × ℤ}
    (h : key w p ≤ key w q) : w p ≤ w q :=
  Prod.Lex.monotone_fst _ _ h

theorem sum_ne {w : ℤ × ℤ →+ ℤ} {p q i j : ℤ × ℤ}
    (h : key w i ≤ key w p) (h' : key w j ≤ key w q) (hi : i ≠ p) :
    p + q ≠ i + j := by
  intro he
  have hlt := add_lt_add_of_lt_of_le (lt_of_le_of_ne h (fun he => hi (key_inj w he))) h'
  rw [← key_add, ← key_add, he] at hlt
  exact lt_irrefl _ hlt

end Weights
end K1484.Quantum

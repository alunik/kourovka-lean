import K814.Input
namespace K814

/-- Order of the jumps in an isolated central rank-one series. One
is assigned to an extra singleton bottom level. -/
structure ISeries {G : Type} [Group G] (r : G → G → Prop) : Prop where
  refl : ∀ x, r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  total : ∀ x y, r x y ∨ r y x
  bot : ∀ x, r 1 x
  sep : ∀ x, r x 1 → x = 1
  mul : ∀ {x y z}, r x z → r y z → r (x*y) z
  inv : ∀ x, r x⁻¹ x
  iso : ∀ x (n : ℕ), 0 < n → r x (x^n)
  central : ∀ x y, x ≠ 1 → ¬r x (x*y*x⁻¹*y⁻¹)
  rankOne : ∀ x y, x ≠ 1 → r x y → r y x →
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ ¬ r x (x^m*y^n)

theorem ISeries.laws {G : Type} [Group G] (s : ISeries (R (G := G))) : Laws G :=
  ⟨s.refl,s.trans,s.total,s.mul,s.inv,s.bot⟩

end K814

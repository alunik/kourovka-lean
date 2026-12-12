import K1411.Basic

namespace K1411

private theorem countable_polynomial (A : Type) [Semiring A] [Countable A] :
    Countable (Polynomial A) := by
  have h : Function.Injective (Polynomial.coeff : Polynomial A → ℕ →₀ A) := by
    intro a b hab
    exact Polynomial.ext (fun n => DFunLike.congr_fun hab n)
  exact h.countable

/-- Recording the four polynomial entries embeds G into a countable type. -/
theorem countable_G : Countable G := by
  let _ : Countable D := countable_polynomial ℚ
  let _ : Countable R := countable_polynomial D
  have h : Function.Injective (fun g : G => fun i j : Fin 2 => g i j) := by
    intro a b hab
    exact Subtype.ext hab
  exact h.countable

end K1411

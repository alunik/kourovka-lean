import K1618.Defs

noncomputable section
namespace K1618

variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B] {S : Stage Q A}

/-- Shift and coordinate identities needed from the group of integer-indexed sequences. -/
structure ShiftSpec (E : Step S B) (W : Type) [Group W] [LinearOrder W] where
  δ : MulAut W
  mono : Monotone δ
  v : B → W
  q : W →* Q
  v_add : ∀ x y, v (x + y) = v x * v y
  v_nonzero : v E.v ≠ 1
  q_v : q (v E.v) = 1
  q_shift : ∀ i : ℕ, q ((δ ^ (i + 1)) (v E.v)) = S.letter i
  conj_seed : δ (v E.v) * v E.v * (δ (v E.v))⁻¹ = v (E.act (S.base S.seed) E.v)
  conj_ker : ∀ (w : W) (b : B), E.f b = 0 → w * v b * w⁻¹ = v (E.act (q w) b)

end K1618

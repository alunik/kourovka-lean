import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Nat

namespace K1352.Match

/-- Recovering inputs in one order and encoding in another gives a matching
   respecting both orders. Only one finite nontrivial test algebra is needed. -/
theorem hall {Q P B : Type} [Finite Q] [Finite P] [Finite B] [Nontrivial B]
    (hQ kQ : Q → ℕ) (hP kP : P → ℕ) (g : (Q → B) → P → B)
    (encode : ∀ p a b, (∀ q, kQ q < kP p → a q = b q) → g a p = g b p)
    (decode : ∀ q a b, (∀ p, hP p < hQ q → g a p = g b p) → a q = b q) :
    ∃ m : Q → P, Function.Injective m ∧ ∀ q, hP (m q) < hQ q ∧ kQ q < kP (m q) := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite P
  let N : Q → Finset P := fun q => Finset.univ.filter fun p => hP p < hQ q ∧ kQ q < kP p
  have H : ∀ s : Finset Q, s.card ≤ (s.biUnion N).card := by
    intro s
    let b₀ : B := Classical.choice (inferInstance : Nonempty B)
    let ext (a : s → B) (q : Q) : B := if h : q ∈ s then a ⟨q,h⟩ else b₀
    let proj (a : s → B) (p : s.biUnion N) : B := g (ext a) p
    have inj : Function.Injective proj := by
      intro a b e
      have eq : ∀ n : ℕ, ∀ q : Q, kQ q = n → ext a q = ext b q := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro q hq
          by_cases inS : q ∈ s
          · apply decode
            intro p hp
            by_cases ke : kQ q < kP p
            · have inN : p ∈ s.biUnion N := Finset.mem_biUnion.mpr
                ⟨q,inS,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,ke⟩⟩
              exact congrFun e ⟨p,inN⟩
            · apply encode
              intro q' hq'
              exact ih (kQ q') (hq ▸ lt_of_lt_of_le hq' (Nat.le_of_not_gt ke)) q' rfl
          · simp [ext, inS]
      funext q
      simpa [ext, q.property] using eq (kQ q) q rfl
    have c := Fintype.card_le_of_injective proj inj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at c
    exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)).mp c
  obtain ⟨m,inj,edges⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp H
  exact ⟨m,inj,fun q => (Finset.mem_filter.mp (edges q)).2⟩

end K1352.Match

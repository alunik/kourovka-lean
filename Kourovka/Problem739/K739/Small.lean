import K739.Defs

/-! For the small primes the first two relations and normalization already
annihilate the array. The argument uses the cycles on the projective line. -/

noncomputable section
open Equiv
namespace K739
namespace Small
variable {p : ℕ} [Fact p.Prime] {s t : ℕ} {y : V (Pt p)}

private def rot (u : Pt p) : Pt p := (negRecip u).map (· - 1)

private theorem invEntry {x z : ZMod p} (h : x * z = -1) :
    negRecip (some x) = some z := by
  have hx : x ≠ 0 := by
    intro e
    simp [e] at h
  simp only [negRecip, ite_eq_right hx, Option.some.injEq]
  apply mul_left_cancel₀ hx
  rw [mul_neg, mul_inv_cancel₀ hx, h]

private theorem two (h : Rows (A p) (B p) s t y) (x u : Pt p) :
    y (x,u) + y (negRecip x, negRecip u) = 0 :=
  congrFun h.1 (x,u)

private theorem three (h : Rows (A p) (B p) s t y) (x u : Pt p) :
    y (x,u) + y (rot x, rot u) + y (rot (rot x), rot (rot u)) = 0 := by
  have hv := congrFun h.2.1 (A p x, A p u)
  simp only [Pi.add_apply, Pi.zero_apply, act, push, pow_two, mul_inv_rev,
    Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply] at hv
  exact hv

private def Row (y : V (Pt p)) (x : Pt p) := ∀ u, y (x,u) = 0

private theorem byB (h : Rows (A p) (B p) s t y) (x : Pt p)
    (h₁ : Row y (negRecip x)) : Row y x := by
  intro u
  simpa only [h₁ _, add_zero] using two h x u

private theorem byR (h : Rows (A p) (B p) s t y) (x : Pt p)
    (h₁ : Row y (rot x)) (h₂ : Row y (rot (rot x))) : Row y x := by
  intro u
  simpa only [h₁ _, h₂ _, add_zero] using three h x u

private theorem fixed (h : Rows (A p) (B p) s t y) (x u : Pt p)
    (hx : negRecip x = x) (hu : negRecip u = u) : y (x,u) = 0 := by
  have e := two h x u
  rw [hx, hu] at e
  linarith

private theorem small2 (s t : ℕ) : Test 2 s t := by
  intro y h hinf
  have h0 : Row y (some 0) := by
    apply byB h
    rw [show negRecip (some 0 : Pt 2) = none by decide]
    exact hinf
  have b1 : negRecip (some 1 : Pt 2) = some 1 := invEntry (by decide)
  have r1 : rot (some 1 : Pt 2) = some 0 := by rw [rot, b1]; decide
  have h1 : Row y (some 1) := by
    apply byR h
    · rw [r1]
      exact h0
    · rw [r1, show rot (some 0 : Pt 2) = none by decide]
      exact hinf
  funext ⟨x,u⟩
  have hx : ∀ x : Pt 2, x = none ∨ x = some 0 ∨ x = some 1 := by decide
  rcases hx x with rfl | rfl | rfl
  · exact hinf u
  · exact h0 u
  · exact h1 u

private theorem small3 (s t : ℕ) : Test 3 s t := by
  intro y h hinf
  have h0 : Row y (some 0) := by
    apply byB h
    rw [show negRecip (some 0 : Pt 3) = none by decide]
    exact hinf
  have b2 : negRecip (some 2 : Pt 3) = some 1 := invEntry (by decide)
  have r2 : rot (some 2 : Pt 3) = some 0 := by rw [rot, b2]; decide
  have h2 : Row y (some 2) := by
    apply byR h
    · rw [r2]
      exact h0
    · rw [r2, show rot (some 0 : Pt 3) = none by decide]
      exact hinf
  have b1 : negRecip (some 1 : Pt 3) = some 2 := invEntry (by decide)
  have h1 : Row y (some 1) := byB h _ (by rw [b1]; exact h2)
  funext ⟨x,u⟩
  have hx : ∀ x : Pt 3, x = none ∨ x = some 0 ∨ x = some 1 ∨ x = some 2 := by decide
  rcases hx x with rfl | rfl | rfl | rfl
  · exact hinf u
  · exact h0 u
  · exact h1 u
  · exact h2 u

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem small5 (s t : ℕ) : Test 5 s t := by
  intro y h hinf
  have hx : ∀ x : Pt 5, x = none ∨ x = some 0 ∨ x = some 1 ∨ x = some 2 ∨
      x = some 3 ∨ x = some 4 := by decide
  have b0 : negRecip (some 0 : Pt 5) = none := by decide
  have b1 : negRecip (some 1 : Pt 5) = some 4 := invEntry (by decide)
  have b2 : negRecip (some 2 : Pt 5) = some 2 := invEntry (by decide)
  have b3 : negRecip (some 3 : Pt 5) = some 3 := invEntry (by decide)
  have b4 : negRecip (some 4 : Pt 5) = some 1 := invEntry (by decide)
  have r0 : rot (some 0 : Pt 5) = none := by decide
  have r1 : rot (some 1 : Pt 5) = some 3 := by rw [rot, b1]; decide
  have r2 : rot (some 2 : Pt 5) = some 1 := by rw [rot, b2]; decide
  have r3 : rot (some 3 : Pt 5) = some 2 := by rw [rot, b3]; decide
  have r4 : rot (some 4 : Pt 5) = some 0 := by rw [rot, b4]; decide
  have ri : rot (none : Pt 5) = some 4 := by decide
  have h0 : Row y (some 0) := byB h _ (by rw [b0]; exact hinf)
  have h4 : Row y (some 4) := by
    apply byR h
    · rw [r4]; exact h0
    · rw [r4, r0]; exact hinf
  have h1 : Row y (some 1) := byB h _ (by rw [b1]; exact h4)
  -- Both remaining indices are fixed by B. The cycle (1 3 2) now
  -- propagates zeros from the two mixed pairs to all of row 2.
  have h23 := fixed h _ _ b2 b3
  have h32 := fixed h _ _ b3 b2
  have h21 : y (some 2, some 1) = 0 := by
    simpa only [r2, r1, r3, h1 _, h32, add_zero] using three h (some 2) (some 1)
  have h31 : y (some 3, some 1) = 0 := by
    simpa only [r3, r1, r2, h1 _, h23, add_zero] using three h (some 3) (some 1)
  have h34 : y (some 3, some 4) = 0 := by
    simpa only [b3, b4, h31, add_zero] using two h (some 3) (some 4)
  have h20 : y (some 2, some 0) = 0 := by
    simpa only [r2, r1, r0, ri, h1 _, h34, add_zero] using three h (some 2) (some 0)
  have h2 : Row y (some 2) := by
    intro u
    rcases hx u with rfl | rfl | rfl | rfl | rfl | rfl
    · have bi : negRecip (none : Pt 5) = some 0 := rfl
      simpa only [b2, bi, h20, add_zero] using two h (some 2) none
    · exact h20
    · exact h21
    · exact fixed h _ _ b2 b2
    · exact h23
    · simpa only [b2, b4, h21, add_zero] using two h (some 2) (some 4)
  have h3 : Row y (some 3) := by
    apply byR h
    · rw [r3]; exact h2
    · rw [r3, r2]; exact h1
  funext ⟨x,u⟩
  rcases hx x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hinf u
  · exact h0 u
  · exact h1 u
  · exact h2 u
  · exact h3 u
  · exact h4 u

end Small

theorem small_test {p : ℕ} [Fact p.Prime] (h : p < 7) (s t : ℕ) : Test p s t := by
  have hp : p.Prime := Fact.out
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
    interval_cases p <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
  rcases hcases with rfl | rfl | rfl
  · exact Small.small2 s t
  · exact Small.small3 s t
  · exact Small.small5 s t

end K739

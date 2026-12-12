import K2148.Duality
import K2148.Limit

/-! Exact counterexample formulation for Kourovka 21.48. -/

namespace K2148

def Counterexample : Prop :=
  ∃ (G : Type) (_ : Group G),
    (∀ f : FreeGroup Bool →* G, ¬ Function.Injective f) ∧
    ∃ q : G → ℝ, (∃ D : ℝ, ∀ x y, |q (x*y) - q x - q y| ≤ D) ∧
      (∀ (x : G) (i : ℤ), q (x ^ i) = (i : ℝ) * q x) ∧
      (∀ R : ℝ, ∃ x, R < q x) ∧ (∃ x y, q (x*y) ≠ q x + q y)

variable {E : Type} [Group E] {z : E} {D : ℝ} {N : Subgroup E}

theorem Charge.not_additive (h : Charge N z D) (hp : DerivedPower N z) :
    ∃ q : E → ℝ, HQ q D ∧ q z = 1 ∧ (∀ x y, x⁻¹*y ∈ N → q x = q y) ∧
      ∃ x y, q (x*y) ≠ q x + q y := by
  obtain ⟨q, hq, hz, hN⟩ := h
  refine ⟨q, hq, hz, hN, ?_⟩
  by_contra! hadd
  have hh (L : List (E × E)) : q (handles L) = 0 := by
    induction L with
    | nil => simp [handles, hq.one]
    | cons p L ih =>
      change q ((p.1*p.2*p.1⁻¹*p.2⁻¹) * handles L) = 0
      rw [hadd, ih, hadd, hadd, hadd, hq.inv, hq.inv]
      ring
  obtain ⟨s, hs, L, hL⟩ := hp
  have hv := hN _ _ hL
  rw [hh, ← zpow_natCast, hq.hom, hz, mul_one, Int.cast_natCast] at hv
  exact (show (0 : ℝ) < s by exact_mod_cast hs).ne hv

theorem Charge.counterexample [N.Normal] (h : Charge N z D) (hp : DerivedPower N z)
    (hfree : ∀ f : FreeGroup Bool →* E, ∃ w, w ≠ 1 ∧ f w ∈ N) :
    Counterexample := by
  obtain ⟨q, hq, hz, hN, x, y, hxy⟩ := h.not_additive hp
  let π := QuotientGroup.mk' N
  let Q : E ⧸ N → ℝ := Quotient.lift q (fun a b hab =>
    hN a b ((QuotientGroup.leftRel_apply (s := N)).mp hab))
  have lift (t : E) : Q (π t) = q t := rfl
  refine ⟨E ⧸ N, inferInstance, no_free N hfree, Q, ⟨D, ?_⟩, ?_, ?_, π x, π y, ?_⟩
  · intro a b
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N b
    exact hq.defect u v
  · intro a i
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N a
    rw [← map_zpow]
    exact hq.hom u i
  · intro R
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨π (z^(n:ℤ)), ?_⟩
    rw [lift, hq.hom, hz, mul_one, Int.cast_natCast]
    exact hn
  · exact hxy

end K2148

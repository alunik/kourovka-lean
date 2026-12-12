import K2148.Duality
import K2148.Loss
import K2148.Adjoin
import K2148.Polygon

/-! The quantitative filling argument on a fixed covering group. -/

namespace K2148

variable {E : Type} [Group E] {z x u : E} {D D' B : ℝ} {N : Subgroup E}

def Survives (N : Subgroup E) (z : E) : Prop :=
  ∀ r : ℤ, z^r ∈ N → r = 0

theorem Estimate.survives (h : Estimate N z D) : Survives N z := by
  intro r hmem
  have h0 := h r [] (by simpa [handles] using hmem)
  simpa using h0

theorem Charge.estimate (h : Charge N z D) : Estimate N z D := by
  obtain ⟨q, hq, hz, hN⟩ := h
  intro r L hr
  have hh := hq.handles_bound L
  rw [hN _ _ hr, hq.hom, hz, mul_one] at hh
  exact hh

theorem Charge.mono (h : Charge N z D) (hle : D ≤ D') : Charge N z D' := by
  obtain ⟨q, hq, hz, hN⟩ := h
  exact ⟨q, ⟨hq.nonneg.trans hle, fun a b => (hq.defect a b).trans hle, hq.hom⟩, hz, hN⟩

theorem DerivedPower.mono {M : Subgroup E} (h : DerivedPower N z) (hle : N ≤ M) :
    DerivedPower M z := by
  obtain ⟨s, hs, L, hL⟩ := h
  exact ⟨s, hs, L, hle hL⟩

/-- The individual polygon input for a specified lift and depth. -/
def Polygons (N : Subgroup E) (z u : E) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (r : ℤ) (L : List (E × E)) (T : List (E × ℤ)),
    (∀ t ∈ T, t.2 ≠ 0) → (handles L * holes T u)⁻¹ * z^r ∈ N →
      MarkedPolygon N z u r L T n B

theorem filling_estimate [N.Normal] {q : E → ℝ} {ε : ℝ} {n : ℕ}
    (hq : HQ q D) (hz : q z = 1) (hN : ∀ x y, x⁻¹*y ∈ N → q x = q y)
    (hu : |q u| ≤ 1/2) (hB : 0 ≤ B) (hε : 0 < ε)
    (hn : 3*B < n) (hdeep : 2*B*D+B ≤ ε*((n:ℝ)-3*B))
    (hpoly : Polygons N z u n B) : Estimate (adjoin N u) z (D+ε) := by
  intro r L hr
  obtain ⟨A, T, hA, hT, hrel, hm⟩ := min_relation hr
  have hcost := (hpoly r A T hT hrel).realizable.estimate hm (by positivity)
  have hc := length_cost (T.map Prod.snd) (by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact hT t ht)
  rw [List.length_map] at hc
  have hq' := hq.handles_mul_bound A (holes T u)
  rw [hN _ _ hrel, hq.hom, hz, mul_one] at hq'
  rw [← hA]
  apply small_loss hq.nonneg hB hε hn hdeep (by positivity) hc hcost
  linarith only [hq', hq.holes_bound hu T]

/-- The geometric hypotheses at a single element.  The threshold is
independent of the choice of the central correction. -/
def Available (A : Subgroup E → Prop) (N : Subgroup E) (z x : E) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∃ a : ℕ, ∀ n : ℕ, a ≤ n → ∀ j : ℤ,
    let u := x^n*z^j
    Polygons N z u n B ∧ (Survives (adjoin N u) z → A (adjoin N u))

variable {A : Subgroup E → Prop}

theorem Available.choose_depth [N.Normal] (hav : Available A N z x)
    {q : E → ℝ} (hq : HQ q D) (hz : q z = 1)
    (hN : ∀ x y, x⁻¹*y ∈ N → q x = q y)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ → ℤ) (hj : ∀ n, |q (x^n*z^(j n))| ≤ 1/2) :
    ∃ n : ℕ, 0 < n ∧ A (adjoin N (x^n*z^(j n))) ∧
      Estimate (adjoin N (x^n*z^(j n))) z (D+ε) := by
  obtain ⟨b, hb, a, h⟩ := hav
  obtain ⟨n, ha, hn, hs⟩ := deep_enough b D ε hε (a+1)
  obtain ⟨hp, hA⟩ := h n (by omega) (j n)
  have he := filling_estimate hq hz hN (hj n) hb hε hn hs hp
  exact ⟨n, by omega, hA he.survives, he⟩

end K2148

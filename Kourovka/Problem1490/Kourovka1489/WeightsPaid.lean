import Kourovka1489.WeightsRank
import Kourovka1489.DoubleCriterion

/-!
# The early paid steps forced by a long gap

A homogeneous piece of Lie degree n+1 corresponds to factor index n.
The total order exponent before degree D is odd when the abelianization
has exponent two in the order formula and the intervening factors are single.
-/

namespace Kourovka1489.Weights

open Finset

universe u

variable (G : Type u) [Group G] [Finite G] {p i a D r : ℕ} {f : ℕ → ℕ}

theorem index_lt_class (hp : p.Prime) (hG : IsPGroup p G)
    (hw : 0 < width G p i) : i < Group.nilpotencyClass G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  by_contra! h
  have hb : gamma G i = ⊥ := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h
  simp [width, weight, hb] at hw

theorem paid_step (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hodd : level G p i % 2 = 1) (hw : width G p i = 2) :
    f i < f (i+1) := by
  have hi := index_lt_class G hp hG (i := i) (by omega)
  have h := profile_mono G hp hG hf (Nat.le_succ i)
  by_contra! hle
  have he : f (i+1) = f i := le_antisymm hle h
  have hd : i ∈ doublesAt G p f (f i) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi, hw.ge⟩, rfl, he, hw⟩
  have := even_at_double G hp hG hf hd
  omega

/-- All r consecutive steps of width two have odd entering exponent and
increase abundance when the initial exponent is odd. -/
theorem paid_block (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hodd : level G p i % 2 = 1) (hw : ∀ k < r, width G p (i+k) = 2) :
    level G p (i+r) % 2 = 1 ∧ f i + r ≤ f (i+r) := by
  induction r with
  | zero => exact ⟨hodd, le_rfl⟩
  | succ r ih =>
    obtain ⟨ho, hle⟩ := ih (fun k hk => hw k (by omega))
    have hr := hw r (by omega)
    constructor
    · rw [Nat.add_succ, level_succ, hr]
      omega
    · exact (Nat.succ_le_succ hle).trans (paid_step G hp hG hf ho hr)

theorem level_before (hD : 2 ≤ D) (hw₀ : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < D-1 → width G p i = 1) :
    level G p (D-1) = D := by
  have h (k : ℕ) (hk : k ≤ D-2) : level G p (1+k) = k+2 := by
    induction k with
    | zero =>
      change level G p (0+1) = 2
      rw [level_succ, hw₀]
      simp [level]
    | succ k ih =>
      rw [Nat.add_succ, level_succ, ih (by omega), hs _ (by omega) (by omega)]
  have hh := h (D-2) le_rfl
  rw [show 1+(D-2) = D-1 by omega] at hh
  omega

theorem no_paid_block (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (hodd : level G p i % 2 = 1)
    (hw : ∀ k ≤ a, width G p (i+k) = 2) : False := by
  have hi := index_lt_class G hp hG (i := i+a) (by rw [hw a le_rfl]; decide)
  have hm := profile_mono G hp hG hf (show i+(a+1) ≤ Group.nilpotencyClass G by omega)
  have hh := (paid_block G hp hG hf hodd (r := a+1) (fun k hk => hw k (by omega))).2
  omega

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

omit [Finite G] in
/-- The rank calculation forces a+1 initial doubles in degrees D through D+a.
Only the comparison of Lie dimension with group width is needed here. -/
theorem window_width [CharP F p] (B : Window F L (D-2))
    {W : ℕ → Submodule F L} [∀ n, Module.Finite F (W n)]
    (h : Homogeneous W) (hx : B.X ∈ W 1) (hy : B.Y ∈ W 1)
    (hdim : ∀ i, Module.finrank F (W (i+1)) ≤ width G p i)
    (hodd : D % 2 = 1) (hD : a+3 ≤ D) (hpD : D+a < p)
    (hwidth : ∀ i, 1 ≤ i → i < p → width G p i ≤ 2) :
    ∀ k ≤ a, width G p (D-1+k) = 2 := by
  intro k hk
  have ho : Odd (D-2) := Nat.odd_iff.mpr (by omega)
  have hw := B.finrank_ge_two h hx hy ho (k := k) (by omega) (by omega : D-2+2+k < p)
  rw [show D-2+2+k = D-1+k+1 by omega] at hw
  exact le_antisymm (hwidth _ (by omega) (by omega)) (hw.trans (hdim _))

/-- Exclude the long-gap case by the Hall profile of the actual group. -/
theorem no_large_gap [CharP F p] (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hend : f (Group.nilpotencyClass G) = a)
    (B : Window F L (D-2)) {W : ℕ → Submodule F L} [∀ n, Module.Finite F (W n)]
    (h : Homogeneous W) (hx : B.X ∈ W 1) (hy : B.Y ∈ W 1)
    (hdim : ∀ i, Module.finrank F (W (i+1)) ≤ width G p i)
    (hodd : D % 2 = 1) (hD : a+3 ≤ D) (hpD : D+a < p)
    (hw₀ : width G p 0 = 2) (hs : ∀ i, 1 ≤ i → i < D-1 → width G p i = 1)
    (hwidth : ∀ i, 1 ≤ i → i < p → width G p i ≤ 2) : False := by
  have ho : level G p (D-1) % 2 = 1 := by
    rw [level_before G (by omega) hw₀ hs, hodd]
  exact no_paid_block G hp hG hf hend ho
    (window_width G B h hx hy hdim hodd hD hpD hwidth)

end Kourovka1489.Weights

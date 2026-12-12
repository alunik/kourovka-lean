import Kourovka1489.Tracked

/-! # Locating the first finitely many wide factors
The first geometric bound is sufficient for the class-count estimate.
-/
namespace Kourovka1489
open Finset
universe u

variable {p j N r : ℕ}

theorem find_scale (_hp : p.Prime) (hj : 3*p ≤ 2*j) (hb : j < p^7) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 6 ∧ 3*p^r ≤ 2*j ∧ 2*j < 3*p^(r+1) := by
  let T := (range 7).filter (fun r => 3*p^r ≤ 2*j)
  have h1 : 1 ∈ T := mem_filter.mpr ⟨by simp, by simpa using hj⟩
  have hn : T.Nonempty := ⟨1,h1⟩
  let r := T.max' hn
  have hr : 1 ≤ r := T.le_max' _ h1
  have ⟨hr',hs⟩ := mem_filter.mp (T.max'_mem hn)
  have hr6 : r < 7 := mem_range.mp hr'
  refine ⟨r, hr, by omega, hs, ?_⟩
  by_contra! h
  by_cases h6 : r = 6
  · rw [h6] at h
    change 3*p^7 ≤ 2*j at h
    omega
  have hr1 : r+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  exact (Nat.lt_irrefl r) (T.le_max' _ hr1)

variable (G : Type u) [Group G] [Finite G]

def NoWindow (p N : ℕ) : Prop :=
  ∀ (j r : ℕ), j < Group.nilpotencyClass G → 2 ≤ width G p j →
    (wideBefore G p (j+1)).card ≤ N → 1 ≤ r → r ≤ 6 →
    3*p^r ≤ 2*(j+1) → 2*(j+1) < 3*p^(r+1) →
    (∀ i, j-p^r ≤ i → i < j → width G p i = 1) → False

theorem position_bound (hp : p.Prime) (hG : IsPGroup p G)
    (hc : Group.nilpotencyClass G < p^7) (hw : NoWindow G p N) :
    ∀ k ≤ N, ∀ j, j < Group.nilpotencyClass G → 2 ≤ width G p j →
      (wideBefore G p (j+1)).card ≤ k → j+1 ≤ (2*3^k)*p := by
  intro k
  induction k with
  | zero =>
    intro _ j _ hj hk
    rw [wideBefore_succ G hj] at hk
    omega
  | succ k ih =>
    intro hk j hj hd hn
    by_cases h : 3*p ≤ 2*(j+1)
    · obtain ⟨r,h1,h6,h₂,h₃⟩ := find_scale hp h (lt_of_le_of_lt hj hc)
      have hw' := hw j r hj hd (hn.trans hk) h1 h6 h₂ h₃
      change ¬ (∀ i, j-p^r ≤ i → i < j → width G p i = 1) at hw'
      push Not at hw'
      obtain ⟨i,hi,hij,hi'⟩ := hw'
      have hic := hij.trans hj
      have hip := width_pos G hp hG hic
      have hie : (wideBefore G p (i+1)).card ≤ k := by
        have hh := card_le_card (wideBefore_mono G p (show i+1 ≤ j from hij))
        rw [wideBefore_succ G hd] at hn
        omega
      have hu := ih (by omega) i hic (by omega) hie
      rw [pow_succ]
      have he : 2*(3^k*3)*p = 3*(2*3^k*p) := by ring
      rw [he]
      omega
    · have hh := Nat.mul_le_mul_right p (show 2 ≤ 2*3^(k+1) from
        Nat.le_mul_of_pos_right _ (by positivity))
      omega

omit [Finite G] in
theorem select_initial
    (hN : N < (wide G p).card) :
    ∃ j, j < Group.nilpotencyClass G ∧ 2 ≤ width G p j ∧
      (wideBefore G p (j+1)).card = N+1 := by
  classical
  let T := (wide G p).filter fun j => N < (wideBefore G p (j+1)).card
  have ht : T.Nonempty := by
    have hn : (wide G p).Nonempty := card_pos.mp (by omega)
    let j := (wide G p).max' hn
    have hs : wide G p ⊆ wideBefore G p (j+1) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((wide G p).le_max' i hi)),
        (mem_filter.mp hi).2⟩
    exact ⟨j,mem_filter.mpr ⟨(wide G p).max'_mem hn,hN.trans_le (card_le_card hs)⟩⟩
  let j := T.min' ht
  have ⟨hm,hl⟩ := mem_filter.mp (T.min'_mem ht)
  have hj : j < Group.nilpotencyClass G := mem_range.mp (mem_filter.mp hm).1
  have hd : 2 ≤ width G p j := (mem_filter.mp hm).2
  refine ⟨j,hj,hd,?_⟩
  change N < (wideBefore G p (j+1)).card at hl
  rw [wideBefore_succ G hd] at hl ⊢
  suffices h : (wideBefore G p j).card ≤ N by omega
  by_contra! hn
  have hn' := card_pos.mp (Nat.zero_le N |>.trans_lt hn)
  let i := (wideBefore G p j).max' hn'
  have hi : i ∈ wideBefore G p j := (wideBefore G p j).max'_mem hn'
  have hij : i < j := mem_range.mp (mem_filter.mp hi).1
  have hs : wideBefore G p j ⊆ wideBefore G p (i+1) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((wideBefore G p j).le_max' k hk)),
      (mem_filter.mp hk).2⟩
  have hiT : i ∈ T := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (hij.trans hj),(mem_filter.mp hi).2⟩,
      hn.trans_le (card_le_card hs)⟩
  exact (Nat.not_le.mpr hij) (T.min'_le i hiT)

end Kourovka1489

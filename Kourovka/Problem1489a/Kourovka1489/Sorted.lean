import Kourovka1489.Runs

/-! Consecutive positive indices in a sufficiently large family of free doubles. -/

namespace Kourovka1489

open Finset

universe u

theorem sorted_doubles (G : Type u) [Group G] [Finite G] {p b R : ℕ} {f : ℕ → ℕ}
    (h : R+1 < (doublesAt G p f b).card) :
    ∃ e : ℕ → ℕ, (∀ k ≤ R, 1 ≤ e k ∧ e k ∈ doublesAt G p f b) ∧
      (∀ k < R, e k < e (k+1) ∧
        ∀ n, e k < n → n < e (k+1) → n ∉ doublesAt G p f b) := by
  let s := (doublesAt G p f b).erase 0
  have hs : R < s.card := by
    have he : (doublesAt G p f b).card - 1 ≤ s.card := pred_card_le_card_erase
    omega
  let d := s.orderEmbOfFin rfl
  let e : ℕ → ℕ := fun k => if hk : k < s.card then d ⟨k, hk⟩ else 0
  have he (k : ℕ) (hk : k < s.card) : e k = d ⟨k, hk⟩ := dif_pos hk
  refine ⟨e, ?_, ?_⟩
  · intro k hk
    have hks := hk.trans_lt hs
    rw [he k hks]
    have hm : d ⟨k, hks⟩ ∈ s := s.orderEmbOfFin_mem rfl _
    obtain ⟨hne, hd⟩ := mem_erase.mp hm
    exact ⟨Nat.pos_of_ne_zero hne, hd⟩
  · intro k hk
    rw [he k (by omega), he (k+1) (by omega)]
    refine ⟨d.strictMono (show k < k+1 from Nat.lt_succ_self _), ?_⟩
    intro n hlo hhi hn
    have hm : n ∈ (s : Set ℕ) := mem_erase.mpr ⟨by omega, hn⟩
    rw [← s.range_orderEmbOfFin rfl] at hm
    obtain ⟨j, hj⟩ := hm
    rw [← hj] at hlo hhi
    have hj₁ : k < j.val := d.strictMono.lt_iff_lt.mp hlo
    have hj₂ : j.val < k+1 := d.strictMono.lt_iff_lt.mp hhi
    omega

end Kourovka1489

import Kourovka1489.Adjacent

/-! Three free steps between two wide layers two degrees apart are
impossible in the two-generator case. Disjoint triples pay separately. -/
namespace Kourovka1489
open Finset
universe u
variable (G : Type u) [Group G] [Finite G] {p i j a b : ℕ} {f : ℕ → ℕ}

theorem free_wide_mem (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hi : i < Group.nilpotencyClass G) (hw : 2 ≤ width G p i)
    (h₁ : f i = b) (h₂ : f (i+1) = b) : i ∈ doublesAt G p f b :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,hw⟩,h₁,h₂,
    le_antisymm (width_le_two G hp hG hf (h₂.trans h₁.symm)) hw⟩

theorem triple_paid (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (h0 : width G p 0 = 2) (ht : i+2 < Group.nilpotencyClass G)
    (h₁ : 2 ≤ width G p i) (h₂ : 2 ≤ width G p (i+2)) :
    f i < f (i+3) := by
  have h := profile_mono G hp hG hf
  by_contra! he
  have h3 : f (i+3) = f i := le_antisymm he (h (by omega))
  have h1 : f (i+1) = f i := le_antisymm ((h (show i+1 ≤ i+3 by omega)).trans he) (h (by omega))
  have h2 : f (i+2) = f i := le_antisymm ((h (show i+2 ≤ i+3 by omega)).trans he) (h (by omega))
  have hi := free_wide_mem G hp hG hf (by omega) h₁ rfl h1
  have hj := free_wide_mem G hp hG hf ht h₂ h2 h3
  have hm : i+1 ∈ doublesAt G p f (f i) := by
    by_contra hn
    have hodd := consecutive_doubles_odd G hp hG hf hi hj (by omega)
      (by intro k hk hk'; rwa [show k = i+1 by omega])
    omega
  exact Adjacent.no_free_after_pair G hp hG hf h0 hi hm ht (h3.trans h2.symm)

theorem no_odd_block (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) ≤ a) (h0 : width G p 0 = 2)
    (ht : 4*a+2 < Group.nilpotencyClass G)
    (hw : ∀ n ≤ 2*a+1, 2 ≤ width G p (2*n)) : False := by
  have hm := profile_mono G hp hG hf
  have hpay (k : ℕ) (hk : k ≤ a) : f (4*k) < f (4*k+3) := by
    apply triple_paid G hp hG hf h0 (by omega)
    · rw [show 4*k = 2*(2*k) by omega]
      exact hw _ (by omega)
    · rw [show 4*k+2 = 2*(2*k+1) by omega]
      exact hw _ (by omega)
  have hsteps (k : ℕ) (hk : k ≤ a) : k ≤ f (4*k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      exact (Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hpay k (by omega)))).trans
        (hm (by omega))
  have hlast := (hsteps a le_rfl).trans_lt (hpay a le_rfl)
  exact (Nat.not_le.mpr hlast) ((hm ht).trans hend)

end Kourovka1489

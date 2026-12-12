import K1845.Chart
import K1845.Shift
import K1845.Sparse
import K1845.Depth
import K1845.Windows

namespace K1845
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p n s : ℕ} [Fact p.Prime] {f : ℕ → ℕ}

theorem MaxClass.short (h : MaxClass G p n) (v : Values G n f)
    (hs : 1 ≤ s) (hc : ∀ I : Finset ℕ, (∀ i ∈ I, 2 ≤ i) → (I.image f).card ≤ s)
    (a r c t : ℕ) (ha : 2 ≤ a) (hr : a+s ≤ r) (ht : t < n) (hp : t < p)
    (hm : f r = 2*r+1+c) (ht' : f r + c + a + s - 1 ≤ t)
    (hb : ∀ k, a ≤ k → f k ≤ t → 2*k+1+c ≤ f k)
    (he : ∀ k, a ≤ k → k < r → 2*k+1+c < f k) : False := by
  have hsmall := mixed (G := G) (c := c) (t := t+1) ha (by
    intro k hk
    rw [v.eq]
    by_cases hu : f k ≤ t
    · exact antiL ((min_le_right _ _).trans (hb k hk hu))
    · exact antiL (by omega))
  have hearly := mixed (G := G) (c := c+1) (t := f r) ha (by
    intro k hk
    rw [v.eq]
    rcases lt_or_ge k r with hkr | hkr
    · have := he k hk hkr
      exact antiL (by omega)
    · exact antiL ((min_le_left _ _).trans (h.increasing v hkr)))
  have hns := h.no_skips (by omega : 2 ≤ r) (v.low r) (by omega) (v.eq r)
  obtain ⟨g,hg⟩ := h.uniform ht hp
  obtain ⟨C,hd,hrec,hz⟩ := chart h ha ht g hg hsmall
  apply sparse_impossible f hs ha hr hm ht' hp hc C hd hrec
  · intro i hi hi'
    apply (hz _ _ hi (by omega : a ≤ f r) (by omega)).mpr
    exact force_zero hm (by omega) hns hsmall hearly hi (by omega) (by omega)
  · intro heq
    have H := (hz r (r+1) (by omega) (by omega) (by omega)).mp heq
    rw [hns, show r+(r+1)+c+1 = f r+1 by omega] at H
    exact (h.strictStep (by omega : 1 ≤ f r) (by omega)).not_ge H
  · intro k hk hkr
    have e := he k hk hkr
    apply (hz k (k+1) hk (by omega) (by omega)).mpr
    exact (commutator_mono_right (antiL (Nat.le_succ k))).trans
      ((v.eq k).le.trans (antiL (by omega)))
  · intro k hk htk hne
    have hl : f k ≤ 2*k+1+c := by
      by_contra! hu
      apply hne
      apply (hz k (k+1) hk (by omega) (by omega)).mpr
      exact (commutator_mono_right (antiL (Nat.le_succ k))).trans
        ((v.eq k).le.trans (antiL (by omega)))
    exact le_antisymm hl (hb k hk (hl.trans htk))

end K1845

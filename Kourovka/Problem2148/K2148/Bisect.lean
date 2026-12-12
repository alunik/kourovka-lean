import K2148.ShortcutMetric

/-! Bisection bounds for shortcut walks with fixed endpoints. -/
namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G}
  {D R : ℕ}

namespace Shortcuts

/-- An original interval between shortcut neighbors has bounded radius
in the new metric, by quasiconvexity of each left coset. -/
theorem neighbor (hs : X.Shortcuts Y H) (hc : X.Convex H R)
    {a b z : G} (h : Y.d a b ≤ 1) (hz : X.Between a b z) : Y.d z a ≤ R+1 := by
  rcases (hs a b).mp h with h | h
  · unfold Between at hz
    rw [Y.symm]
    exact (hs.le a z).trans (by omega)
  · let U : G ⧸ H := QuotientGroup.mk a
    have huv := hc U a b z rfl h.symm hz
    obtain ⟨u, hu, hzu⟩ := X.nearest z U
    have := hs.le z u
    have := (hs u a).mpr (.inr hu)
    have := Y.tri z u a
    omega

/-- For short walks one may pay the thinness constant at every step.
Above the cutoff the fixed fraction of length pays for each bisection. -/
private theorem half_budget (D L m : ℕ) (hm : m < L) (hhalf : 2*m ≤ L+1) :
    D + D * min m (32*D+2) + m/16 ≤ D * min L (32*D+2) + L/16 := by
  by_cases h : L ≤ 32*D+2
  · have hmul := Nat.mul_le_mul_left D (show min m (32*D+2) + 1 ≤ L by omega)
    rw [Nat.mul_succ] at hmul
    rw [min_eq_left h]
    omega
  · have hmul := Nat.mul_le_mul_left D (min_le_right m (32*D+2))
    rw [min_eq_right (le_of_not_ge h)]
    omega

private theorem bisect_aux (hs : X.Shortcuts Y H) (ht : X.Thin D) (hc : X.Convex H R)
    {L : ℕ} {p : ℕ → G} (hp : Y.Walk p L) (z : G) (hz : X.Between (p 0) (p L) z) :
    ∃ i ≤ L, Y.d z (p i) ≤ R+1 + D * min L (32*D+2) + L/16 := by
  induction L using Nat.strong_induction_on generalizing p z with
  | h L ih =>
    by_cases hL : L ≤ 1
    · have h := hp.dist (Nat.zero_le L) le_rfl
      have h' := hs.neighbor hc (show Y.d (p 0) (p L) ≤ 1 by omega) hz
      exact ⟨0, Nat.zero_le _, by omega⟩
    let m := L/2
    have hm : m < L := by unfold m; omega
    have hm' : L-m < L := by unfold m; omega
    obtain ⟨w, hw, hd⟩ := ht _ _ (p m) _ hz
    have hd' := (hs.le z w).trans hd
    rcases hw with hw | hw
    · have hwk : Y.Walk p m := fun i hi => hp i (by omega)
      obtain ⟨i, hi, hdist⟩ := ih m hm hwk w hw
      have := Y.tri z w (p i)
      have := half_budget D L m hm (by unfold m; omega)
      exact ⟨i, by omega, by omega⟩
    · let q : ℕ → G := fun i => p (m+i)
      have hwk : Y.Walk q (L-m) := fun i hi => hp (m+i) (by omega)
      have hq : X.Between (q 0) (q (L-m)) w := by
        simpa [q, Nat.add_sub_of_le hm.le] using hw
      obtain ⟨i, hi, hdist⟩ := ih (L-m) hm' hwk w hq
      have := Y.tri z w (q i)
      have := half_budget D L (L-m) hm' (by unfold m; omega)
      exact ⟨m+i, by omega, show Y.d z (q i) ≤ _ by omega⟩

/-- Coarse comparison with an arbitrary shortcut walk. -/
theorem bisect (hs : X.Shortcuts Y H) (ht : X.Thin D) (hc : X.Convex H R) :
    ∃ C : ℕ, ∀ {p : ℕ → G} {L : ℕ}, Y.Walk p L → ∀ z, X.Between (p 0) (p L) z →
      ∃ i ≤ L, Y.d z (p i) ≤ C + L/16 := by
  refine ⟨R+1 + D * (32*D+2), ?_⟩
  intro p L hp z hz
  obtain ⟨i, hi, hd⟩ := bisect_aux hs ht hc hp z hz
  have := Nat.mul_le_mul_left D (min_le_right L (32*D+2))
  exact ⟨i, hi, by omega⟩

end Shortcuts
end K2148.Cay

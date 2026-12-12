import K2148.Values
import K2148.Coordinate

namespace K2148
open Classical
noncomputable section

variable {G : Type} [Group G] {H : Subgroup G} {U : G ⧸ H} {h : G} {t : G → ℝ}
  {X Y : Cay G} {K : ℕ} {a b c x y z : G} {L : ℝ}

theorem Coordinate.chain (ht : Coordinate H h t) (hx : At U x) (hy : At U y) (hz : At U z) :
    t (x⁻¹ * y) + t (y⁻¹ * z) = t (x⁻¹ * z) := by
  rw [← ht.add _ (QuotientGroup.eq.mp (hx.trans hy.symm)) _
    (QuotientGroup.eq.mp (hy.trans hz.symm)), mul_assoc, mul_inv_cancel_left]

theorem Coordinate.loop (ht : Coordinate H h t) (hx : At U x) (hy : At U y) (hz : At U z) :
    t (x⁻¹ * y) + t (y⁻¹ * z) + t (z⁻¹ * x) = 0 := by
  rw [ht.chain hx hy hz, ht.chain hx hz hx, inv_mul_cancel]
  simpa using ht.power 0

namespace Cay
theorem Proper.localBound (hp : X.Proper) (t : G → ℝ) (K : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, X.d x y ≤ 2*K → |t (x⁻¹ * y)| ≤ L := by
  obtain ⟨L, hL⟩ := ((hp 1 (2*K)).image (fun y => |t y|)).bddAbove
  refine ⟨max L 0, le_max_right _ _, fun x y he => le_trans (hL ?_) (le_max_left _ _)⟩
  exact ⟨x⁻¹*y, by
    change X.d 1 (x⁻¹*y) ≤ 2*K
    rw [← X.left x 1 (x⁻¹*y), mul_one, mul_inv_cancel_left]
    exact he, rfl⟩

theorem Forced.close_points (hf : X.Forced Y H K)
    (hx : Y.Nearest a U x) (hy : Y.Nearest a U y) : X.d x y ≤ K := by
  by_contra! hn
  have e := (hf _ _ _ _ _ hx hy hn).1
  rw [Cross, Y.self] at e
  omega

theorem Forced.pick_le (hf : X.Forced Y H K) (ht : Coordinate H h t)
    (hl : ∀ v w, X.d v w ≤ 2*K → |t (v⁻¹ * w)| ≤ L)
    (hx : Y.Nearest a U x) (hy : Y.Nearest b U y) :
    |Y.pick t a b U - t (x⁻¹ * y)| ≤ 2*L := by
  obtain ⟨v,w,hv,hw,he⟩ := Y.pick_witness t a b U
  have hvx := abs_le.mp (hl v x (by have := hf.close_points hv hx; omega))
  have hyw := abs_le.mp (hl y w (by have := hf.close_points hy hw; omega))
  have h₁ := ht.chain hv.1 hx.1 hy.1
  have h₂ := ht.chain hv.1 hy.1 hw.1
  rw [he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def contrib (X Y : Cay G) (K : ℕ) (t : G → ℝ) (a b : G) (U : G ⧸ H) : ℝ :=
  if X.Separator Y K a b U then Y.valAt t a b U else 0

theorem Forced.contrib_le (hf : X.Forced Y H K) (ht : Coordinate H h t) (hL : 0 ≤ L)
    (hl : ∀ v w, X.d v w ≤ 2*K → |t (v⁻¹ * w)| ≤ L)
    (hx : Y.Nearest a U x) (hy : Y.Nearest b U y) :
    |X.contrib Y K t a b U - t (x⁻¹ * y)| ≤ 2*L := by
  unfold contrib
  split
  · have e := ht.chain hx.1 hy.1 hx.1
    rw [inv_mul_cancel, show t 1 = 0 by simpa using ht.power 0] at e
    have e₁ := abs_le.mp (hf.pick_le ht hl hx hy)
    have e₂ := abs_le.mp (hf.pick_le ht hl hy hx)
    unfold valAt
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i he
    have hs : X.d x y ≤ 2*K := le_of_not_gt fun h => he (.inr ⟨x,y,hx,hy,h⟩)
    rw [zero_sub, abs_neg]
    linarith [hl x y hs]

theorem Forced.tri_le (hf : X.Forced Y H K) (ht : Coordinate H h t) (hL : 0 ≤ L)
    (hl : ∀ v w, X.d v w ≤ 2*K → |t (v⁻¹ * w)| ≤ L) (a b c : G) (U : G ⧸ H) :
    |X.contrib Y K t a b U + X.contrib Y K t b c U + X.contrib Y K t c a U| ≤ 6*L := by
  obtain ⟨x,hx⟩ := Y.nearest a U
  obtain ⟨y,hy⟩ := Y.nearest b U
  obtain ⟨z,hz⟩ := Y.nearest c U
  have h₁ := abs_le.mp (hf.contrib_le ht hL hl hx hy)
  have h₂ := abs_le.mp (hf.contrib_le ht hL hl hy hz)
  have h₃ := abs_le.mp (hf.contrib_le ht hL hl hz hx)
  have := ht.loop hx.1 hy.1 hz.1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Cancels.zero (hc : X.Cancels Y K a b c U) (t : G → ℝ) :
    X.contrib Y K t a b U + X.contrib Y K t b c U + X.contrib Y K t c a U = 0 := by
  obtain ⟨hab,hac,hbc,he⟩ := hc
  simp only [contrib, ite_eq_left hab, ite_eq_right hbc, ite_eq_left hac.symm,
    Y.valAt_reverse t a c U, Y.valAt_congr t a b U he, add_zero, add_neg_cancel]
end Cay
end
end K2148

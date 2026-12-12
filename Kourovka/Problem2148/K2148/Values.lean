import K2148.SeparatorMetric
import Mathlib.Tactic.Ring

namespace K2148.Cay
open Classical
noncomputable section
variable {G : Type} [Group G] {H : Subgroup G} (Y : Cay G)
  (t : G → ℝ) (a b : G) (U : G ⧸ H)

def values : Set ℝ :=
  {r | ∃ x y, Y.Nearest a U x ∧ Y.Nearest b U y ∧ r = t (x⁻¹ * y)}

theorem values_nonempty : (Y.values t a b U).Nonempty := by
  obtain ⟨x,hx⟩ := Y.nearest a U
  obtain ⟨y,hy⟩ := Y.nearest b U
  exact ⟨_,x,y,hx,hy,rfl⟩

def pick : ℝ := (Y.values_nonempty t a b U).choose

theorem pick_witness : ∃ x y, Y.Nearest a U x ∧ Y.Nearest b U y ∧
    Y.pick t a b U = t (x⁻¹ * y) := (Y.values_nonempty t a b U).choose_spec

theorem pick_congr {c d : G} {V : G ⧸ H} (h : Y.values t a b U = Y.values t c d V) :
    Y.pick t a b U = Y.pick t c d V := by
  let select := fun S : Set ℝ => if hs : S.Nonempty then hs.choose else 0
  have he := congrArg select h
  simpa only [pick, select, dite_eq_left (Y.values_nonempty _ _ _ _)] using he

theorem pick_translate (g : G) : Y.pick t (g*a) (g*b) (g • U) = Y.pick t a b U := by
  apply Y.pick_congr
  ext r
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    refine ⟨g⁻¹*x,g⁻¹*y,?_,?_,?_⟩
    · apply (Y.nearest_smul_iff g).mp
      rwa [mul_inv_cancel_left]
    · apply (Y.nearest_smul_iff g).mp
      rwa [mul_inv_cancel_left]
    · simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using e
  · rintro ⟨x,y,hx,hy,e⟩
    exact ⟨g*x,g*y,(Y.nearest_smul_iff g).mpr hx,(Y.nearest_smul_iff g).mpr hy,
      by simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using e⟩

theorem pick_same (ha : At U a) (hb : At U b) : Y.pick t a b U = t (a⁻¹ * b) := by
  obtain ⟨x,y,hx,hy,he⟩ := Y.pick_witness t a b U
  rw [← Y.sep (hx.2.trans (Y.dist_zero.mpr ha)), ← Y.sep (hy.2.trans (Y.dist_zero.mpr hb))] at he
  exact he

def valAt : ℝ := (Y.pick t a b U - Y.pick t b a U) / 2

theorem valAt_translate (g : G) : Y.valAt t (g*a) (g*b) (g • U) = Y.valAt t a b U := by
  rw [valAt, valAt, pick_translate, pick_translate]

theorem valAt_reverse : Y.valAt t b a U = - Y.valAt t a b U := by
  unfold valAt
  ring

theorem valAt_congr {c : G} (he : ∀ z, Y.Nearest b U z ↔ Y.Nearest c U z) :
    Y.valAt t a b U = Y.valAt t a c U := by
  have h₁ : Y.pick t a b U = Y.pick t a c U := by
    apply Y.pick_congr
    ext r
    simp only [values, Set.mem_ofPred_eq, he]
  have h₂ : Y.pick t b a U = Y.pick t c a U := by
    apply Y.pick_congr
    ext r
    simp only [values, Set.mem_ofPred_eq, he]
  rw [valAt, valAt, h₁,h₂]

end
end K2148.Cay

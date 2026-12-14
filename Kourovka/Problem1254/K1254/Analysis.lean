import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Choose

/-! Real ties for comparisons and interpolation along a period. -/

noncomputable section
open Filter Set Topology

namespace K1254

/-- Only the endpoint signs, continuity and scaling of a comparison are used. -/
structure Good (F : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (fun v : ℝ × ℝ => F v.1 v.2)
  hom : ∀ c : ℝ, 0 < c → ∀ x y, F (c * x) (c * y) = c * F x y
  pos : 0 < F 1 0
  neg : F 0 1 < 0

private theorem right_of_eventually {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∃ x, a < x ∧ P x := by
  have h' : ∀ᶠ x in 𝓝[>] a, P x := h.filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and h').exists

private theorem Good.large {F : ℝ → ℝ → ℝ} (h : Good F) :
    ∀ᶠ x in atTop, 0 < F x 1 := by
  have hc : Continuous (fun y => F 1 y) :=
    h.cont.comp (continuous_const.prodMk continuous_id)
  have hs : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < F 1 y :=
    hc.continuousAt.eventually (eventually_gt_nhds h.pos)
  have hi : ∀ᶠ x in atTop, 0 < F 1 x⁻¹ :=
    tendsto_inv_atTop_zero.eventually hs
  filter_upwards [hi, eventually_gt_atTop (0 : ℝ)] with x hx hpos
  have H := h.hom x hpos 1 x⁻¹
  rw [mul_one, mul_inv_cancel₀ hpos.ne'] at H
  exact H.symm ▸ mul_pos hpos hx

/-- The last nonpositive point before the positive tail is a tie. -/
theorem boundary {F : ℝ → ℝ → ℝ} (h : Good F) :
    ∃ r : ℝ, 0 < r ∧ F r 1 = 0 ∧ ∀ x, r < x → 0 < F x 1 := by
  have hc : Continuous (fun x => F x 1) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  let S := {x : ℝ | F x 1 ≤ 0}
  have hs : IsClosed S := isClosed_le hc continuous_const
  obtain ⟨B, hB⟩ := eventually_atTop.1 h.large
  have hb : BddAbove S := by
    refine ⟨B, fun x hx => ?_⟩
    exact le_of_not_gt (fun hlt => (hB x hlt.le).not_ge hx)
  have right : ∀ x, sSup S < x → 0 < F x 1 :=
    fun x hx => lt_of_not_ge (fun hn => hx.not_ge (le_csSup hb hn))
  have neg : ∀ᶠ x in 𝓝 (0 : ℝ), F x 1 < 0 :=
    hc.continuousAt.eventually (eventually_lt_nhds h.neg)
  obtain ⟨a, ha, hfa⟩ := right_of_eventually neg
  refine ⟨sSup S, ha.trans_le (le_csSup hb hfa.le), ?_, right⟩
  refine le_antisymm (hs.csSup_mem ⟨a, hfa.le⟩ hb) (le_of_not_gt ?_)
  intro hlt
  have neg' : ∀ᶠ x in 𝓝 (sSup S), F x 1 < 0 :=
    hc.continuousAt.eventually (eventually_lt_nhds hlt)
  obtain ⟨x, hx, hfx⟩ := right_of_eventually neg'
  exact (right x hx).not_ge hfx.le

private theorem Good.swap {F : ℝ → ℝ → ℝ} (h : Good F) :
    Good (fun x y => -F y x) where
  cont := (h.cont.comp (continuous_snd.prodMk continuous_fst)).neg
  hom := by
    intro c hc x y
    rw [h.hom c hc, mul_neg]
  pos := neg_pos.mpr h.neg
  neg := neg_neg_of_pos h.pos

private theorem large_right {F : ℝ → ℝ → ℝ} (h : Good F) {r : ℝ} (hr : 0 < r)
    (δ : ℝ) : ∃ b, δ < b ∧ F r b < 0 := by
  obtain ⟨x, hx, hx'⟩ := (h.swap.large.and (eventually_gt_atTop (δ / r))).exists
  have he : F 1 x < 0 := neg_pos.mp hx
  refine ⟨r * x, (div_lt_iff₀' hr).mp hx', ?_⟩
  have H := h.hom r hr 1 x
  rw [mul_one] at H
  exact H.symm ▸ mul_neg_of_pos_of_neg hr he

/-- Above a fixed positive bound only finitely many periods divide a fixed difference. -/
private def bad (δ d : ℝ) : Set ℝ :=
  {z | δ ≤ z ∧ ∃ n : ℤ, n ≠ 0 ∧ d = (n : ℝ) * z}

private theorem finite_bad {δ : ℝ} (hδ : 0 < δ) (d : ℝ) : (bad δ d).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|d| / δ)
  apply ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).image (fun n : ℤ => d / (n : ℝ))).subset
  rintro z ⟨hz, n, hn, he⟩
  have bound : |(n : ℝ)| * δ ≤ |d| := by
    rw [he, abs_mul, abs_of_pos (hδ.trans_le hz)]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hnN : |n| ≤ (N : ℤ) := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, Int.cast_natCast]
    exact ((le_div_iff₀ hδ).mpr bound).trans hN.le
  refine ⟨n, abs_le.mp hnN, ?_⟩
  exact (div_eq_iff (Int.cast_ne_zero.mpr hn)).mpr (he.trans (mul_comm _ _))

/-- Interpolate when the prescribed sample points lie in distinct period classes. -/
private theorem interpolate {r z : ℝ} (E : Set ℝ)
    (sep : ∀ a ∈ E, ∀ b ∈ E, ∀ n : ℤ, a + (n : ℝ) * z = b → a = b) :
    ∃ H : ℝ → ℝ, (∀ t, H (t + z) = H t) ∧ ∀ t ∈ E, H t = t / r := by
  let S : ℝ → Set ℝ := fun t => {a | a ∈ E ∧ ∃ n : ℤ, a + (n : ℝ) * z = t}
  have shift (t : ℝ) : S (t + z) = S t := by
    ext a
    constructor
    · rintro ⟨ha, n, hn⟩
      refine ⟨ha, n - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hn,
        add_sub_cancel_right]
    · rintro ⟨ha, n, hn⟩
      refine ⟨ha, n + 1, ?_⟩
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hn]
  refine ⟨fun t => sSup (S t) / r, fun t => by simp only [shift t], ?_⟩
  intro t ht
  have hs : S t = {t} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨ht, 0, by simp⟩, ?_⟩
    rintro a ⟨ha, n, hn⟩
    exact sep a ha t ht n hn
  simp only [hs, csSup_singleton]

/-- Choose one of the infinitely many ties and a periodic interpolant. -/
theorem period {F : ℕ → ℝ → ℝ → ℝ} {r : ℝ} (h : ∀ p, Good (F p)) (hr : 0 < r)
    (mono : ∀ z p, 0 < z → 0 < F 0 r z → 0 < F p r z)
    (uniq : ∀ z p q, 0 < z → F p r z = 0 → F q r z = 0 → p = q)
    (D : Finset ℝ) :
    ∃ (p : ℕ) (z : ℝ) (H : ℝ → ℝ), 0 < z ∧ F p r z = 0 ∧
      (∀ t, H (t + z) = H t) ∧ ∀ t ∈ D, H (t + r) - H t = 1 := by
  have hc (p : ℕ) : Continuous (fun z => F p r z) :=
    (h p).cont.comp (continuous_const.prodMk continuous_id)
  have h0 : 0 < F 0 r 0 := by
    have he := (h 0).hom r hr 1 0
    rw [mul_one, mul_zero] at he
    exact he.symm ▸ mul_pos hr (h 0).pos
  have near : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < F 0 r z :=
    (hc 0).continuousAt.eventually (eventually_gt_nhds h0)
  obtain ⟨δ, hδ, hpos⟩ := right_of_eventually near
  have tie (p : ℕ) : ∃ z, δ ≤ z ∧ F p r z = 0 := by
    obtain ⟨b, hb, hneg⟩ := large_right (h p) hr δ
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hb.le (hc p).continuousOn
      (show (0 : ℝ) ∈ Icc (F p r b) (F p r δ) from
        ⟨hneg.le, (mono δ p hδ hpos).le⟩)
    exact ⟨z, hz.1, he⟩
  choose Z hZ he using tie
  have hi : Function.Injective Z := by
    intro p q hpq
    exact uniq (Z p) p q (hδ.trans_le (hZ p)) (he p) (hpq.symm ▸ he q)
  let E : Set ℝ := (D : Set ℝ) ∪ ((fun t => t + r) '' (D : Set ℝ))
  have fin : E.Finite := D.finite_toSet.union (D.finite_toSet.image _)
  have fb : (⋃ a ∈ E, ⋃ b ∈ E, bad δ (b - a)).Finite :=
    fin.biUnion fun a _ => fin.biUnion fun b _ => finite_bad hδ _
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finite fb
  have sep : ∀ a ∈ E, ∀ b ∈ E, ∀ n : ℤ, a + (n : ℝ) * Z p = b → a = b := by
    intro a ha b hb n hn
    by_cases hzero : n = 0
    · simpa [hzero] using hn
    apply False.elim
    apply hp
    exact Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion₂.mpr
      ⟨b, hb, hZ p, n, hzero, by rw [← hn, add_sub_cancel_left]⟩⟩
  obtain ⟨H, hper, hval⟩ := interpolate (r := r) E sep
  refine ⟨p, Z p, H, hδ.trans_le (hZ p), he p, hper, ?_⟩
  intro t ht
  have htr : t + r ∈ E := Or.inr ⟨t, ht, rfl⟩
  rw [hval _ htr, hval _ (Or.inl ht), ← sub_div, add_sub_cancel_left, div_self hr.ne']

end K1254

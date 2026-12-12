import K55.SlopeObserved

/-! The entire output at one place, including bounds in global coordinates. -/
noncomputable section
set_option autoImplicit false
namespace K55
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def GaugeConclusion (v : AbsoluteValue K ℝ) (b : Basis (Fin d) K V)
    (P Q : V ≃+ V) (a c : K) : Prop :=
  ∃ p : Residue.Gauge v V, (∀ x, p (a • P x) = p x) ∧ (∀ x, p (c • Q x) = p x) ∧
    ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x, p x ≤ 1 → v (b.coord i x) ≤ C

structure LocalSlopes (w : SlopePlace K) (b : Basis (Fin d) K V)
    (P Q : V ≃+ V) (r s : ℝ) where
  t : Fin d → Plane
  fst : ((∑ i, (t i).1 : ℚ) : ℝ) = logWeight w.θ r
  snd : ((∑ i, (t i).2 : ℚ) : ℝ) = logWeight w.θ s
  weight : ∀ i, Nonempty (GlobalWeight w P Q (t i))
  pure : ∀ a c : K, a ≠ 0 → c ≠ 0 →
    (∀ i, ((t i).1 : ℝ) + logWeight w.θ (w.v a) = 0 ∧
      ((t i).2 : ℝ) + logWeight w.θ (w.v c) = 0) → GaugeConclusion w.v b P Q a c

namespace SlopePlace
variable (w : SlopePlace K) (b : Basis (Fin d) K V)
    {P Q : V ≃+ V} {R S : SlopeOp w.FieldAt (Fin d → w.FieldAt)}
    (hR : ∀ x, R (w.coords b x) = w.coords b (P x))
    (hS : ∀ x, S (w.coords b x) = w.coords b (Q x))

include hR hS in
theorem local_slopes [Nonempty (Fin d)] (hs : GlobalSimple K P Q)
    {q : K} (hq : w.v q = 1) (hc : ∀ x, S (R x) = w.incl q • R (S x)) :
    Nonempty (LocalSlopes w b P Q R.detNorm S.detNorm) := by
  have h1 : ‖w.incl q‖ = 1 := (w.incl_norm q).trans hq
  have hn : w.incl q ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have h2 : ‖(w.incl q)⁻¹‖ = 1 := by rw [norm_inv,h1,inv_one]
  have h : ∀ x, R (S x) = (w.incl q)⁻¹ • S (R x) := by
    intro x
    rw [hc,inv_smul_smul₀ hn]
  have hex := exists_rational_slopes R S h2 h w.neg w.rational_norm
  rw [Module.finrank_fin_fun] at hex
  obtain ⟨t,ht⟩ := hex
  refine ⟨⟨t,ht.sum_fst,ht.sum_snd,?_,?_⟩⟩
  · intro i
    obtain ⟨p⟩ := ht.weight i
    exact ⟨w.globalWeight b p hR hS hs⟩

  · intro a c ha hc hz
    have hz' : ∀ i, ((t i).1 : ℝ) + logWeight w.θ ‖w.incl a‖ = 0 ∧
        ((t i).2 : ℝ) + logWeight w.θ ‖w.incl c‖ = 0 := by simpa only [incl_norm] using hz
    obtain ⟨p,hp,hq⟩ := ht.isometry w.neg ((map_ne_zero w.incl).mpr ha)
      ((map_ne_zero w.incl).mpr hc) hz'
    refine ⟨w.pullGauge b p,?_,?_,w.pullGauge_bound b p⟩
    · intro x
      change p (w.coords b (a • P x)) = p (w.coords b x)
      rw [w.coords_smul,← hR,hp]
    · intro x
      change p (w.coords b (c • Q x)) = p (w.coords b x)
      rw [w.coords_smul,← hS,hq]

end SlopePlace
end K55

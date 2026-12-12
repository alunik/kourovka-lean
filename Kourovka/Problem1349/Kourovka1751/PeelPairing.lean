import Kourovka1751.Base

open Filter Topology Set
noncomputable section
namespace K1751.Peel
universe u

/-- The symmetry moves points arbitrarily near the identity. At each center
we remove the center on one side or the other, compatibly with the symmetry. -/
structure Pairing (G : Type u) [Group G] [TopologicalSpace G] where
  f : G → G
  cont : Continuous f
  invol : ∀ x, f (f x) = x
  one : f 1 = 1
  moves : ∃ᶠ x in 𝓝 (1 : G), f x ≠ x
  cut : G → G → G
  sides : ∀ t, cut t = (fun x => x * t⁻¹) ∨ cut t = (fun x => t⁻¹ * x)
  pair : ∀ t, ∀ᶠ x in 𝓝 t, cut (f t) (f x) = f (cut t x)

namespace Pairing
variable {G : Type u} [Group G] [TopologicalSpace G] (P : Pairing G)

theorem inj : Function.Injective P.f := by
  intro x y h
  rw [← P.invol x, h, P.invol]

theorem atOne (x : G) : P.cut 1 x = x := by
  rcases P.sides 1 with h|h <;> simp [h]

theorem self (t : G) : P.cut t t = 1 := by
  rcases P.sides t with h|h <;> simp [h]

theorem cut_inj (t : G) : Function.Injective (P.cut t) := by
  intro x y h
  rcases P.sides t with he|he <;> simpa only [he, mul_left_inj, mul_right_inj] using h

variable [IsTopologicalGroup G]

theorem cut_cont (t : G) : Continuous (P.cut t) := by
  rcases P.sides t with h|h <;> rw [h] <;> fun_prop

/-- Lift all sufficiently close residuals into any neighborhood of the input. -/
theorem lift (t x : G) (A : G → Prop) (ha : ∀ᶠ z in 𝓝 x, A z) :
    ∀ᶠ v in 𝓝 (P.cut t x), ∃ z, A z ∧ P.cut t z = v := by
  rcases P.sides t with h|h
  · have ht : Tendsto (fun z : G => z * t) (𝓝 (P.cut t x)) (𝓝 x) := by
      have hc : Continuous (fun z : G => z * t) := continuous_id.mul continuous_const
      simpa only [h, inv_mul_cancel_right] using hc.tendsto (P.cut t x)
    filter_upwards [ht.eventually ha] with v hv
    exact ⟨v * t, hv, by simp [h]⟩
  · have ht : Tendsto (fun z : G => t * z) (𝓝 (P.cut t x)) (𝓝 x) := by
      have hc : Continuous (fun z : G => t * z) := continuous_const.mul continuous_id
      simpa only [h, mul_inv_cancel_left] using hc.tendsto (P.cut t x)
    filter_upwards [ht.eventually ha] with v hv
    exact ⟨t * v, hv, by simp [h]⟩

/-- Conjugation by an involution with no neighborhood of commuting elements. -/
theorem conjugation (a : G) (ha : a⁻¹ = a)
    (hn : ¬ ∀ᶠ x in 𝓝 (1 : G), a * x = x * a) : Nonempty (Pairing G) := by
  let f : G → G := fun x => a * x * a⁻¹
  have hi : ∀ x, f (f x) = x := by
    intro x
    change a * (a * x * a⁻¹) * a⁻¹ = x
    calc
      _ = a * (a⁻¹ * x * a) * a⁻¹ := by rw [ha]
      _ = x := by group
  have hm : ∃ᶠ x in 𝓝 (1 : G), f x ≠ x := by
    apply not_eventually.mp hn |>.mono
    intro x hx he
    apply hx
    exact mul_inv_eq_iff_eq_mul.mp he
  refine ⟨⟨f, by unfold f; fun_prop, hi, by simp [f], hm,
    fun t x => x * t⁻¹, fun _ => Or.inl rfl, ?_⟩⟩
  intro t
  filter_upwards with x
  unfold f
  group

/-- If every involution commutes locally, inversion works. At nonfixed pairs
the well-order selects opposite sides for removing the two centers. -/
theorem inverse (hn : ¬ AllSq G)
    (hc : ∀ a : G, a⁻¹ = a → ∀ᶠ x in 𝓝 (1 : G), a * x = x * a) :
    Nonempty (Pairing G) := by
  classical
  let q (t : G) := if WellOrderingRel t t⁻¹ then (fun x => t⁻¹ * x)
    else (fun x => x * t⁻¹)
  have hm : ∃ᶠ x in 𝓝 (1 : G), x⁻¹ ≠ x := by
    simpa only [Filter.Frequently, ne_eq, not_not, inv_eq_iff_mul_eq_one, AllSq] using hn
  refine ⟨⟨Inv.inv, continuous_inv, inv_inv, inv_one, hm, q, ?_, ?_⟩⟩
  · intro t
    unfold q
    split <;> simp
  intro t
  rcases trichotomous_of WellOrderingRel t t⁻¹ with h|h|h
  · filter_upwards with x
    simp [q, h, asymm h, mul_inv_rev]
  · have ht : Tendsto (fun x : G => t⁻¹ * x) (𝓝 t) (𝓝 1) := by
      have hc' : Continuous fun x : G => t⁻¹ * x := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using hc'.tendsto t
    filter_upwards [ht.eventually (hc t h.symm)] with x hx
    have he : Commute t x := by
      simpa only [mul_inv_cancel_left] using
        (Commute.refl t).mul_right (show Commute t (t⁻¹ * x) from hx)
    have hi : ¬ WellOrderingRel t t := fun hr => asymm hr hr
    simp only [q, h.symm, ite_eq_right hi, mul_inv_rev, he.inv_right.eq]
  · filter_upwards with x
    simp [q, h, asymm h, mul_inv_rev]

theorem exists_of_not_allSq (hn : ¬ AllSq G) : Nonempty (Pairing G) := by
  by_cases h : ∀ a : G, a⁻¹ = a → ∀ᶠ x in 𝓝 (1 : G), a * x = x * a
  · exact inverse hn h
  rw [not_forall] at h
  obtain ⟨a, ha⟩ := h
  exact conjugation a (not_imp.mp ha).1 (not_imp.mp ha).2

end Pairing
end K1751.Peel

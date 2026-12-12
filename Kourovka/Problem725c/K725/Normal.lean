import K725.Defs

namespace K725

/-- The elements whose left translations carry E onto itself form a subgroup. -/
private def multipliers {G : Type} [Group G] (E : Set G) : Subgroup G where
  carrier := {a | ∀ e ∈ E, a * e ∈ E ∧ a⁻¹ * e ∈ E}
  one_mem' := by
    intro e he
    simp [he]
  mul_mem' := by
    intro a b ha hb e he
    rw [mul_inv_rev, mul_assoc, mul_assoc]
    exact ⟨(ha _ (hb e he).1).1, (hb _ (ha e he).2).2⟩
  inv_mem' := by
    intro a ha e he
    rw [inv_inv]
    exact (ha e he).symm

/-- If E contains the generators and the squares of its elements preserve E in both
directions, the normal closure of any set of such multipliers also preserves E. -/
theorem normal {ι : Type} (E : Set (FreeGroup ι)) (hgen : ∀ i, FreeGroup.of i ∈ E)
    (hsq : ∀ a ∈ E, ∀ e ∈ E, a^2 * e ∈ E ∧ (a^2)⁻¹ * e ∈ E)
    (S : Set (FreeGroup ι)) (hS : ∀ a ∈ S, ∀ e ∈ E, a * e ∈ E ∧ a⁻¹ * e ∈ E) :
    ∀ w ∈ Subgroup.normalClosure S, ∀ e ∈ E, w * e ∈ E := by
  let H := multipliers E
  have hsquare (a) (ha : a ∈ E) : a ^ 2 ∈ H := hsq a ha
  have acts (s) (hs : s ∈ H) : ∀ e ∈ E, s * e ∈ E ∧ s⁻¹ * e ∈ E := hs
  have hnormal : H.Normal := by
    constructor
    intro s hs g
    induction g using FreeGroup.induction_on generalizing s with
    | one => simpa using hs
    | of i =>
      let a := FreeGroup.of i
      have ha : a ∈ E := hgen i
      have hsa : s * a ∈ E := (acts s hs a ha).1
      change a * s * a⁻¹ ∈ H
      rw [show a * s * a⁻¹ = s⁻¹ * (s * a)^2 * (a^2)⁻¹ by
        rw [pow_two (s * a)]
        group]
      exact H.mul_mem (H.mul_mem (H.inv_mem hs) (hsquare _ hsa))
        (H.inv_mem (hsquare _ ha))
    | inv_of i ih =>
      let a := FreeGroup.of i
      have h₂ : a ^ 2 ∈ H := hsquare _ (hgen i)
      change a⁻¹ * s * (a⁻¹)⁻¹ ∈ H
      rw [show a⁻¹ * s * (a⁻¹)⁻¹ = (a^2)⁻¹ * (a * s * a⁻¹) * a^2 by group]
      exact H.mul_mem (H.mul_mem (H.inv_mem h₂) (ih s hs)) h₂
    | mul a b ia ib =>
      simpa only [mul_inv_rev, mul_assoc] using ia _ (ib s hs)
  have hsub : S ⊆ H := fun a ha => hS a ha
  have hle : Subgroup.normalClosure S ≤ H := Subgroup.normalClosure_le_normal hsub
  intro w hw e he
  exact (acts w (hle hw) e he).1

end K725

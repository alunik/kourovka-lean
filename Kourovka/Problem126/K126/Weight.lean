import K126.Orbit
import K126.Vector

/-! A vector coefficient for each seven-element subset of the first lift. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace K126
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {G : Type} [Group G]

structure Rigid (π : F →* G) (s : G →* Multiplicative k) : Prop where
  shift : ∀ w, s (π w) = concrete.σ w
  pow : ∀ w, concrete.σ w ≠ 1 → π w ^ 49 = 1 ∧ π w ^ 7 ≠ 1
  common : ∀ u v : F, concrete.σ u ≠ 1 → concrete.σ v ≠ 1 →
      ∀ i : ℕ, π u ^ 7 = (π v ^ 7)^i → ∃ j : ℕ, concrete.ρ u = (concrete.ρ v)^j

variable {π : F →* G} {s : G →* Multiplicative k}

theorem Rigid.order (r : Rigid π s) {w : F} (hw : concrete.σ w ≠ 1) :
    orderOf ((π w) ^ 7) = 7 := by
  exact orderOf_eq_prime (by rw [← pow_mul]; exact (r.pow w hw).1) (r.pow w hw).2

theorem Rigid.zero (r : Rigid π s) (w : F) : s (π w ^ 7) = 1 := by
  rw [map_pow, r.shift]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

def Eligible (π : F →* G) (O : Finset G) (w : F) : Prop :=
  concrete.σ w ≠ 1 ∧ tr (π w ^ 7) O = O

def coeff (π : F →* G) (O : Finset G) : V :=
  if h : ∃ w, Eligible π O w then vec h.choose else 0

def weight (π : F →* G) (s : G →* Multiplicative k) (O : Finset G) (j : k) : k :=
  if ∃ t ∈ O, (s t).toAdd = j then coeff π O j else 0

theorem coeff_eq (r : Rigid π s) {w : F} {O : Finset G} (hc : O.card = 7)
    (hw : concrete.σ w ≠ 1) (he : tr (π w ^ 7) O = O) : coeff π O = vec w := by
  have h : ∃ v, Eligible π O v := ⟨w,hw,he⟩
  rw [coeff, dite_eq_left h]
  obtain ⟨hv, ht⟩ := h.choose_spec
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show O.card > 0 by omega)
  have hm : π h.choose ^ 7 * x ∈ orb (π w ^ 7) x := by
    rw [orb_eq (r.order hw) he hc hx]
    exact tr_of_mem ht hx
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact vec_eq _ _ hv hw (r.common _ _ hv hw i (mul_right_cancel hi.symm))

theorem tr_card (z : G) (O : Finset G) : (tr z O).card = O.card :=
  Finset.card_image_of_injective _ (fun _ _ e => mul_left_cancel e)

theorem eligible_move (π : F →* G) {O : Finset G} {v : F} (hv : Eligible π O v) (u : F) :
    Eligible π (tr (π u) O) (u * v * u⁻¹) := by
  refine ⟨by rw [map_mul, map_mul, map_inv, mul_comm (concrete.σ u), mul_inv_cancel_right]; exact hv.1, ?_⟩
  rw [map_mul, map_mul, map_inv, conj_pow]
  have he := congrArg (tr (π u)) hv.2
  simp only [tr, Finset.image_image, Function.comp_def, mul_assoc, inv_mul_cancel_left] at he ⊢
  exact he

theorem coeff_move (r : Rigid π s) (O : Finset G) (hc : O.card = 7) (u : F) :
    coeff π (tr (π u) O) = concrete.ρ u (coeff π O) := by
  by_cases h : ∃ v, Eligible π O v
  · obtain ⟨v,hv⟩ := h
    have hu := eligible_move π hv u
    rw [coeff_eq r ((tr_card _ _).trans hc) hu.1 hu.2, vec_conj u v hv.1,
      coeff_eq r hc hv.1 hv.2]
  · have hn : ¬ ∃ v, Eligible π (tr (π u) O) v := by
      rintro ⟨v,hv⟩
      have hu := eligible_move π hv u⁻¹
      rw [map_inv, tr_inv] at hu
      exact h ⟨_,hu⟩
    rw [coeff, dite_eq_right hn, coeff, dite_eq_right h, map_zero]

theorem weight_invariant (r : Rigid π s) {w : F} (hw : concrete.σ w ≠ 1)
    {O : Finset G} (hc : O.card = 7) (j : k) :
    weight π s (tr (π w ^ 7) O) j = weight π s O j := by
  have he : (∃ t ∈ tr (π w ^ 7) O, (s t).toAdd = j) ↔ ∃ t ∈ O, (s t).toAdd = j := by
    constructor
    · rintro ⟨t,ht,he⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      rw [map_mul, r.zero, one_mul] at he
      exact ⟨x,hx,he⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨_, mem_image_of_mem _ hx, by rw [map_mul, r.zero, one_mul, he]⟩
  have e := coeff_move r O hc (w ^ 7)
  rw [map_pow, concrete.moving w hw] at e
  unfold weight
  exact if_congr he (congrFun e j) rfl
end K126

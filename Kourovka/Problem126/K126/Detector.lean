import K126.Lift
import K126.DetectorMatrix

/-! Seven moving edge counts are recorded by the top corner of a matrix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace K126
namespace Uni

variable {G : Type} [Group G] (π : F →* G)

def translate (G : Type) [Group G] : G →* MulAut (G → Mˣ) where
  toFun g := {
    toFun := fun f h => f (g⁻¹ * h)
    invFun := fun f h => f (g * h)
    left_inv := by intro f; ext h : 1; simp
    right_inv := by intro f; ext h : 1; simp
    map_mul' := by intro f t; rfl
  }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext h
    change f ((1 : G)⁻¹ * h) = f h
    simp
  map_mul' := by
    intro g g'
    apply MulEquiv.ext
    intro f
    funext h
    change f ((g * g')⁻¹ * h) = f (g'⁻¹ * (g⁻¹ * h))
    rw [mul_inv_rev, mul_assoc]

abbrev Wreath (G : Type) [Group G] :=
  SemidirectProduct (G → Mˣ) G (translate G)

def readout (J : Fin 7 → G) : F →* Wreath G := FreeGroup.lift fun e =>
  ⟨fun h => liftUnit (fun i => if e = false ∧ h * J i = 1 then 1 else 0),
    π (FreeGroup.of e)⟩

def lamp (J : Fin 7 → G) (w : F) (h : G) : Mˣ := (readout π J w).left h

lemma readout_right (J : Fin 7 → G) (w : F) : (readout π J w).right = π w := by
  have e : SemidirectProduct.rightHom.comp (readout π J) = π := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, readout, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun e w

lemma lamp_mul (J : Fin 7 → G) (v w : F) (h : G) :
    lamp π J (v * w) h = lamp π J v h * lamp π J w ((π v)⁻¹ * h) := by
  unfold lamp
  rw [map_mul, SemidirectProduct.mul_left, readout_right]
  rfl

lemma lamp_one (J : Fin 7 → G) (h : G) : lamp π J 1 h = 1 := by
  rw [lamp, map_one]
  rfl

lemma lamp_gen (J : Fin 7 → G) (e : Bool) (h : G) :
    lamp π J (FreeGroup.of e) h =
      liftUnit (fun i => if e = false ∧ h * J i = 1 then 1 else 0) := by
  rw [lamp, readout, FreeGroup.lift_apply_of]

lemma lamp_inv (J : Fin 7 → G) (w : F) (h : G) :
    lamp π J w⁻¹ h = (lamp π J w (π w * h))⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  have he := lamp_mul π J w w⁻¹ (π w * h)
  rw [mul_inv_cancel, lamp_one, inv_mul_cancel_left] at he
  exact he.symm

lemma lamp_upper (J : Fin 7 → G) (w : F) (h : G) : Upper (lamp π J w h).val := by
  induction w using FreeGroup.induction_on generalizing h with
  | one => rw [lamp_one]; exact upper_one
  | of e => rw [lamp_gen]; exact liftUnit_upper _
  | inv_of e ih => rw [lamp_inv]; exact upper_inv (ih _)
  | mul v w ihv ihw => rw [lamp_mul, Units.val_mul]; exact upper_mul (ihv h) (ihw _)

def slot (J : Fin 7 → G) (i : Fin 7) (w : F) (h : G) : k :=
  adj (lamp π J w h).val i

lemma slot_mul (J : Fin 7 → G) (i : Fin 7) (v w : F) (h : G) :
    slot π J i (v * w) h = slot π J i v h + slot π J i w ((π v)⁻¹ * h) := by
  unfold slot
  rw [lamp_mul, Units.val_mul, adj_mul (lamp_upper _ _ _ _) (lamp_upper _ _ _ _)]

lemma slot_gen (J : Fin 7 → G) (i : Fin 7) (e : Bool) (h : G) :
    slot π J i (FreeGroup.of e) h = if e = false ∧ h * J i = 1 then 1 else 0 := by
  rw [slot, lamp_gen, liftUnit_adj]

lemma slot_one (J : Fin 7 → G) (i : Fin 7) (h : G) :
    slot π J i 1 h = 0 := by
  rw [slot, lamp_one]
  exact Matrix.one_apply_ne (ne_of_lt Fin.castSucc_lt_succ)

lemma slot_inv (J : Fin 7 → G) (i : Fin 7) (w : F) (h : G) :
    slot π J i w⁻¹ h = -slot π J i w (π w * h) := by
  have e := slot_mul π J i w w⁻¹ (π w * h)
  rw [mul_inv_cancel, inv_mul_cancel_left, slot_one] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)

def edge (w : F) (h : G) : k := slot π (fun _ => 1) 0 w h

lemma edge_slot (J : Fin 7 → G) (i : Fin 7) (w : F) (h : G) :
    slot π J i w h = edge π w (h * J i) := by
  unfold edge
  induction w using FreeGroup.induction_on generalizing h with
  | one => rw [slot_one, slot_one]
  | of e => rw [slot_gen, slot_gen, mul_one]
  | inv_of e ih => rw [slot_inv, slot_inv, ih, mul_assoc]
  | mul v w hv hw => rw [slot_mul, slot_mul, hv, hw, mul_assoc]

lemma edge_finite (w : F) : (Function.support (edge π w)).Finite := by
  change (Function.support (slot π (fun _ => 1) 0 w)).Finite
  induction w using FreeGroup.induction_on with
  | one =>
    apply (Set.finite_empty (α := G)).subset
    intro h he
    exact False.elim (he (slot_one _ _ _ _))
  | of e =>
    apply (Set.finite_singleton (1 : G)).subset
    intro h he
    change h = 1
    by_contra hn
    apply he
    simp [slot_gen, hn]
  | inv_of e ih =>
    apply (ih.preimage (f := fun h => π (FreeGroup.of e) * h)
      (fun _ _ _ _ he => mul_left_cancel he)).subset
    intro h he
    change slot π (fun _ => 1) 0 (FreeGroup.of e) (π (FreeGroup.of e) * h) ≠ 0
    intro hz
    apply he
    rw [slot_inv, hz, neg_zero]
  | mul v w hv hw =>
    apply (hv.union (hw.preimage (f := fun h => (π v)⁻¹ * h)
      (fun _ _ _ _ he => mul_left_cancel he))).subset
    intro h he
    by_cases h₁ : slot π (fun _ => 1) 0 v h = 0
    · right
      change slot π (fun _ => 1) 0 w ((π v)⁻¹ * h) ≠ 0
      intro hz
      apply he
      rw [slot_mul, h₁, hz, zero_add]
    · exact Or.inl h₁

lemma lamp_pow (J : Fin 7 → G) {w : F} (hw : π w = 1) (n : ℕ) (h : G) :
    lamp π J (w ^ n) h = lamp π J w h ^ n := by
  induction n with
  | zero => rw [pow_zero, lamp_one, pow_zero]
  | succ n ih => rw [pow_succ', lamp_mul, hw, inv_one, one_mul, ih, pow_succ']

variable (hp : ∀ w, concrete.σ w ≠ 1 → π (w ^ 49) = 1)
include hp in
lemma moving_corner (J : Fin 7 → G) (w : F) (hw : concrete.σ w ≠ 1) :
    (lamp π J (w ^ 343) 1).val = 1 + corner (∏ i, edge π (w ^ 49) (J i)) := by
  rw [show (343 : ℕ) = 49 * 7 from rfl, pow_mul, lamp_pow π J (hp w hw),
      Units.val_pow_eq_pow_val, upper_seven (lamp_upper _ _ _ _)]
  refine congrArg (fun v : k => 1 + corner v) ?_
  apply Finset.prod_congr rfl
  intro i _
  exact (edge_slot π J i (w ^ 49) 1).trans (by rw [one_mul])

include hp in
lemma lamp_corner (J : Fin 7 → G) {r : F} (hr : r ∈ R) :
    π r = 1 ∧ ∃ v : k, (lamp π J r 1).val = 1 + corner v := by
  unfold R at hr
  induction hr using Subgroup.closure_induction with
  | mem x hx =>
    change ∃ w : F, concrete.σ w ≠ 1 ∧ x = w ^ 343 at hx
    obtain ⟨w, hw, ex⟩ := hx
    rw [ex]
    exact ⟨by rw [show (343 : ℕ) = 49 * 7 from rfl, pow_mul, map_pow, hp w hw, one_pow],
      _, moving_corner π hp J w hw⟩
  | one =>
    refine ⟨map_one π, 0, ?_⟩
    rw [lamp_one, corner_zero, add_zero]
    rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ex, v, ev⟩ := hx
    obtain ⟨ey, w, ew⟩ := hy
    refine ⟨by rw [map_mul, ex, ey, one_mul], v + w, ?_⟩
    rw [lamp_mul, ex, inv_one, one_mul, Units.val_mul, ev, ew, corner_add]
  | inv x _ hx =>
    obtain ⟨ex, v, ev⟩ := hx
    refine ⟨by rw [map_inv, ex, inv_one], -v, ?_⟩
    rw [lamp_inv, ex, one_mul]
    have e : (lamp π J x 1).val * (1 + corner (-v)) = 1 := by
      rw [ev, corner_add, add_neg_cancel, corner_zero, add_zero]
    calc
      _ = ((lamp π J x 1)⁻¹).val * ((lamp π J x 1).val * (1 + corner (-v))) := by
        rw [e, mul_one]
      _ = _ := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

include hp in
lemma detector_top (J : Fin 7 → G) : ∃ C : F → k,
    (∀ {r t}, r ∈ R → t ∈ R → C (r * t) = C r + C t) ∧
    (∀ w, concrete.σ w ≠ 1 → C (w ^ 343) = ∏ i, edge π (w ^ 49) (J i)) := by
  refine ⟨fun w => (lamp π J w 1).val 0 7, ?_, ?_⟩
  · intro r t hr ht
    obtain ⟨er, v, ev⟩ := lamp_corner π hp J hr
    obtain ⟨_, w, ew⟩ := lamp_corner π hp J ht
    simp only
    erw [lamp_mul, er, inv_one, one_mul, Units.val_mul, ev, ew, corner_add,
        corner_apply, corner_apply, corner_apply]
  · intro w hw
    simp only
    erw [moving_corner π hp J w hw, corner_apply]

end Uni

theorem detector {G : Type} [Group G] (π : F →* G)
    (hp : ∀ w, concrete.σ w ≠ 1 → π (w ^ 49) = 1) : Nonempty (Detector π) := by
  refine ⟨⟨Uni.edge π, Uni.edge_finite π, ?_, ?_, ?_, Uni.detector_top π hp⟩⟩
  · intro h
    simp [Uni.edge, a, Uni.slot_gen]
  · intro h
    simp [Uni.edge, b, Uni.slot_gen]
  · intro v w h
    exact Uni.slot_mul π (fun _ => 1) 0 v w h

end K126


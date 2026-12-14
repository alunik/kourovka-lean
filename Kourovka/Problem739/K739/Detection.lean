import K739.Defs

noncomputable section
open Equiv Classical
namespace K739
namespace Detection

variable {X : Type} [Fintype X] {H : Subgroup (Perm X)}

/-- Vanishing of all sums indexed by a pair and its image. -/
def Vanishes (f : H → ℚ) : Prop :=
  ∀ v w : X × X, (∑ h : H, if push h.val v = w then f h else 0) = 0

omit [Fintype X] in
private theorem push_mul (g h : Perm X) (v : X × X) :
    push (g * h) v = push g (push h v) := rfl

theorem translate {f : H → ℚ} (hf : Vanishes f) (g k : H) :
    Vanishes (fun h => f (g * h * k)) := by
  intro v w
  let e := (Equiv.mulLeft g).trans (Equiv.mulRight k)
  refine Eq.trans ?_ (hf (push (k.val⁻¹) v) (push g.val w))
  apply Fintype.sum_equiv e
  intro h
  have he : e h = g * h * k := rfl
  have hp : push (e h).val (push (k.val⁻¹) v) = push g.val w ↔ push h.val v = w := by
    rw [he, Subgroup.coe_mul, Subgroup.coe_mul, push_mul, ← push_mul k.val,
      mul_inv_cancel, push_mul]
    change push g.val (push h.val v) = push g.val w ↔ _
    simp [push, Prod.ext_iff]
  rw [if_congr hp rfl rfl, he]

variable {p : ℕ} [Fact p.Prime] {Q : Subgroup (Perm (Pt p))}

def IsShift (g : Q) : Prop := ∃ d : ZMod p, g.val = shift d

theorem shift_left (a : Q) (ha : a.val = A p) (g : Q) :
    IsShift (a * g) ↔ IsShift g := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d - 1, ?_⟩
    rw [Subgroup.coe_mul, ha] at hd
    rw [← inv_mul_eq_iff_eq_mul.mpr hd.symm]
    ext x
    cases x <;> simp [A,shift,Equiv.Perm.mul_apply,sub_eq_add_neg,add_assoc]
  · rintro ⟨d, hd⟩
    refine ⟨d + 1, ?_⟩
    rw [Subgroup.coe_mul, ha, hd]
    ext x
    cases x <;> simp [A,shift,Equiv.Perm.mul_apply,add_assoc]

private theorem affine_fixed (d e : ZMod p) (hd : d ≠ 1) (x : ZMod p) :
    d * x + e = x ↔ x = e / (1 - d) := by
  rw [eq_div_iff (sub_ne_zero.mpr hd.symm)]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Double-count the fixed finite points of an element fixing infinity. -/
theorem fixed_weight (h : Q) (c : ℚ)
    (haff : h.val none = none → ∃ d e : ZMod p,
      ∀ x : ZMod p, h.val (some x) = some (d * x + e)) :
    (∑ x : ZMod p, if push h.val (none, some x) = (none, some x) then c else 0) -
      (if push h.val (none, none) = (none, none) then c else 0) +
      (if IsShift h then c else 0) = if h = 1 then (p : ℚ) * c else 0 := by
  by_cases hid : h = 1
  · subst h
    have hi : IsShift (1 : Q) := by
      refine ⟨0, ?_⟩
      ext x
      cases x <;> simp [shift]
    simp [push, hi, ZMod.card]
  rw [ite_eq_right hid]
  by_cases hn : h.val none = none
  · obtain ⟨d,e,he⟩ := haff hn
    by_cases hd : d = 1
    · subst d
      have hs : IsShift h := by
        refine ⟨e, ?_⟩
        ext x
        cases x <;> simp [shift, he, hn]
      have hne : e ≠ 0 := by
        intro he0
        apply hid
        apply Subtype.ext
        ext x
        cases x <;> simp [he, hn, he0]
      simp [push, hn, hs, he, hne]
    · have hs : ¬ IsShift h := by
        rintro ⟨t, ht⟩
        have h0 := he 0
        have h1 := he 1
        rw [ht] at h0 h1
        simp [shift] at h0 h1
        apply hd
        rw [h0] at h1
        exact (add_right_cancel h1).symm
      simp [push, hn, hs, he, affine_fixed d e hd]
  · have hs : ¬ IsShift h := by
      rintro ⟨t, ht⟩
      apply hn
      rw [ht]
      rfl
    simp [push, hn, hs]

private theorem fixed_zero {f : Q → ℚ} (hf : Vanishes f) (v : Pt p × Pt p) :
    (∑ h : Q, if push h.val v = v then f h else 0) = 0 := by
  convert hf v v using 1
  congr!

variable (haff : ∀ g : Q, g.val none = none → ∃ d e : ZMod p,
  ∀ x : ZMod p, g.val (some x) = some (d * x + e))

include haff in
theorem sum_shift {f : Q → ℚ} (hf : Vanishes f) :
    (∑ h : Q, if IsShift h then f h else 0) = (p : ℚ) * f 1 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => fixed_weight i (f i) (haff i))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm] at h
  have hx (x : ZMod p) := fixed_zero hf (none,some x)
  have hn := fixed_zero hf (none, none)
  simp only [hx, hn, Finset.sum_const_zero, sub_zero, zero_add, Fintype.sum_ite_eq'] at h
  exact h

include haff in
theorem at_one {f : Q → ℚ} (hf : Vanishes f) (a : Q) (ha : a.val = A p) :
    f a = f 1 := by
  have h := sum_shift haff (translate hf a 1)
  simp only [mul_one] at h
  have e := Equiv.sum_comp (Equiv.mulLeft a) (fun x : Q => if IsShift x then f x else 0)
  change (∑ x : Q, if IsShift (a * x) then f (a * x) else 0) =
    (∑ x : Q, if IsShift x then f x else 0) at e
  simp only [shift_left a ha] at e
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  exact mul_left_cancel₀ hp (h.symm.trans (e.trans (sum_shift haff hf)))

theorem delete_second {G : Type} [Group G] (a b : G) (f : G → ℚ)
    (ha : ∀ g k, f (g * a * k) = f (g * k))
    (hb : b ^ 2 = 1) (hr : (a * b) ^ 3 = 1) (g k : G) :
    f (g * b * k) = f (g * k) := by
  symm
  calc
    f (g * k) = f (g * (a * b) ^ 3 * k) := by rw [hr, mul_one]
    _ = f (g * b * a * b * a * b * k) := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using ha g (b * a * b * a * b * k)
    _ = f (g * b * b * a * b * k) := by
      simpa only [mul_assoc] using ha (g * b) (b * a * b * k)
    _ = f (g * b * b * b * k) := by
      simpa only [mul_assoc] using ha (g * b * b) (b * k)
    _ = f (g * b * k) := by rw [mul_assoc g b b, ← sq, hb, mul_one]

private def leftFix {G : Type} [Group G] (f : G → ℚ) : Subgroup G where
  carrier := {h | ∀ k, f (h * k) = f k}
  one_mem' := by intro k; rw [one_mul]
  mul_mem' := by
    intro g h hg hh k
    rw [mul_assoc, hg, hh]
  inv_mem' := by
    intro g hg k
    exact (show f k = f (g⁻¹ * k) by simpa using hg (g⁻¹ * k)).symm

theorem constant_zero {f : Q → ℚ} (hf : Vanishes f) (hc : ∀ g, f g = f 1) :
    f = 0 := by
  have h := fixed_zero hf (none, none)
  let S := Finset.univ.filter (fun g : Q => push g.val (none,none) = (none,none))
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, push]⟩
  have he : ∑ a ∈ S, f a = ∑ _a ∈ S, f 1 :=
    Finset.sum_congr rfl (fun a _ => hc a)
  have h0 : ∑ a ∈ S, f a = 0 := by
    unfold S
    rw [Finset.sum_filter]
    exact h
  have hz : (S.card : ℚ) * f 1 = 0 := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using he.symm.trans h0
  have hd := (mul_eq_zero.mp hz).resolve_left (by positivity)
  funext i
  exact (hc i).trans hd

end Detection

open Detection in
theorem detect_pairs {p s t : ℕ} [Fact p.Prime] (q : Pres p s t →* Equiv.Perm (Pt p))
    (ha : q (PresentedGroup.of false) = A p)
    (hb : q (PresentedGroup.of true) = B p)
    (hf : ∀ g : q.range, g.val none = none → ∃ d e : ZMod p, ∀ x : ZMod p,
      g.val (some x) = some (d * x + e)) : Detect q := by
  intro f h
  have hf' : Vanishes f := h
  let a : q.range := q.rangeRestrict (PresentedGroup.of false)
  let b : q.range := q.rangeRestrict (PresentedGroup.of true)
  have hbb : b ^ 2 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, show b.val = B p from hb, sq]
    apply Equiv.ext
    intro x
    exact negRecip_inv x
  have hr : (a * b) ^ 3 = 1 := by
    have hrel := PresentedGroup.one_of_mem
      (show (FreeGroup.of false * FreeGroup.of true) ^ 3 ∈ rels p s t by simp [rels])
    rw [map_pow, map_mul] at hrel
    simpa only [a, b, PresentedGroup.of, map_pow, map_mul, map_one] using congrArg q.rangeRestrict hrel
  have hdel (g k : q.range) : f (g * a * k) = f (g * k) := by
    simpa only [mul_one] using at_one hf (translate hf' g k) a ha
  have hm : ∀ x, PresentedGroup.of x ∈ (leftFix f).comap q.rangeRestrict := by
    intro x
    cases x
    · intro k
      simpa only [one_mul] using hdel 1 k
    · intro k
      simpa only [one_mul] using delete_second a b f hdel hbb hr 1 k
  apply constant_zero hf'
  intro g
  obtain ⟨x,rfl⟩ := q.rangeRestrict_surjective g
  have hv : ∀ k, f (q.rangeRestrict x * k) = f k :=
    PresentedGroup.generated_by _ _ hm x
  simpa only [mul_one] using hv 1

end K739

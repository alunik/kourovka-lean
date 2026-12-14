import Mathlib.Algebra.Field.ZMod
import K20111.Order
import K20111.AverageMoments
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

noncomputable section
namespace K20111.Average
open MvPowerSeries Finset

variable {ι : Type*} {i : Bool} {n m : ℕ} {f g : R} {c e : k}

lemma osum {s : Finset ι} {F : ι → R} (h : ∀ a ∈ s, O n (F a)) :
    O n (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact O.zero n
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun u hu => h u (mem_insert_of_mem hu))

lemma ox (i : Bool) (a : ℕ) : O a (X i ^ a) := by
  simpa only [one_mul] using (O.X i).pow a

lemma kill {n : ℕ} (h : O n f) {a : Bool →₀ ℕ} (ha : a.degree < n) :
    coeff a f = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr ha) h)

def Lead (i : Bool) (n : ℕ) (c : k) (f : R) : Prop :=
  O (n+1) (f - C c * X i ^ n)

lemma Lead.ord (h : Lead i n c f) : O n f := by
  have u : O (n+1) (f - C c * X i ^ n) := h
  simpa only [sub_add_cancel] using
    (u.mono (Nat.le_succ n)).add ((ox i n).mul_left (C c))

lemma Lead.ne (h : Lead i n c f) (hc : c ≠ 0) : f ≠ 0 := by
  intro h0
  have hh := kill (a := Finsupp.single i n) (show O (n+1) (f - C c * X i ^ n) from h)
    (by simp)
  simp [h0, coeff_X_pow, hc] at hh

lemma Lead.mul (h : Lead i n c f) (h' : Lead i m e g) :
    Lead i (n+m) (c*e) (f*g) := by
  unfold Lead at *
  rw [map_mul, pow_add]
  have h₁ := h.mul (Lead.ord h')
  have h₂ := ((ox i n).mul_left (C c)).mul h'
  rw [show n+1+m=n+m+1 by omega] at h₁
  rw [← Nat.add_assoc] at h₂
  convert h₁.add h₂ using 1
  ring

lemma cube_sub (f g : R) : (f-g)^3 = f^3-g^3 := by
  have h3 : (3 : R) = 0 := by
    have hc : (3 : k) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (C (σ := Bool)) hc
  calc
    _ = f^3 - g^3 + 3 * (f*g^2-f^2*g) := by ring
    _ = _ := by rw [h3, zero_mul, add_zero]

lemma Lead.cube (h : Lead i n c f) : Lead i (n*3) (c^3) (f^3) := by
  rw [show n*3=n+n+n by omega, pow_succ, pow_two, pow_succ, pow_two]
  exact (h.mul h).mul h

lemma lead_prod (s : Finset ι) (t : ι → R)
    (ht : ∀ a ∈ s, ∃ n : ℕ, 1 ≤ n ∧ ∃ c : k, c ≠ 0 ∧ Lead i n c (t a)) :
    ∃ L : ℕ, s.card ≤ L ∧ ∃ c : k, c ≠ 0 ∧ Lead i L c (∏ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, 1, one_ne_zero, ?_⟩
    simp [Lead, O]
  | @insert a s ha ih =>
    obtain ⟨n,hn,c,hc,h⟩ := ht a (mem_insert_self ..)
    obtain ⟨l,hl,e,he,h'⟩ := ih fun u hu => ht u (mem_insert_of_mem hu)
    rw [card_insert_of_notMem ha, prod_insert ha]
    exact ⟨n+l, by omega, c*e, mul_ne_zero hc he, h.mul h'⟩

lemma Balanced.bound [DecidableEq ι] {z w : ι → R} {s : Finset ι} {D : R} {L : ℕ}
    (h : Balanced z w s D) (hz : Function.Injective z) (ho : ∀ a, O 1 (z a))
    (hd : O L D) (hs : s.Nonempty) (n : ℕ) :
    O (L + (n+1 - s.card)) (∑ u ∈ s, w u * z u ^ n) := by
  induction n generalizing s w with
  | zero =>
    have hs' := card_pos.mpr hs
    rw [h.short hz hs', Nat.sub_eq_zero_of_le hs', add_zero]
    split <;> first | exact hd | exact O.zero _
  | succ n ih =>
    by_cases hc : s.card = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hc
      have ha : w a = D := by simpa using h a (by simp)
      simpa [ha] using hd.mul ((ho a).pow (n+1))
    obtain ⟨a, ha⟩ := id hs
    have hp := card_pos.mpr hs
    have hp' : (s.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have h₁ := (ho a).mul (ih h (card_pos.mp hp))
    have h₂ := ih (h.erase ha) hp'
    rw [card_erase_of_mem ha] at h₂
    rw [cut z w ha n]
    exact (h₁.mono (by omega)).add (h₂.mono (by omega))
end K20111.Average

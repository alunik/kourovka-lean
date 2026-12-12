import K2180.InflationCanonical

/-! Frames for a marker and for an arbitrary gap. Rounding opposite
ends in opposite directions makes the gap frame reflect correctly. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open K2179.Recurrence Set
open scoped Classical

def tr (k : ℤ) := shift (2*k)
def rf (k : ℤ) := flip (2*k)
def frame (m : ℤ) : Perm := if ternary m then shift m else flip m

theorem tr_val (k : ℤ) (x : ℝ) : tr k x = x + k := by rw [tr,shift_val]; push_cast; ring
theorem rf_val (k : ℤ) (x : ℝ) : rf k x = k - x := by rw [rf,flip_val]; push_cast; ring

theorem tr_inv (k : ℤ) : (tr k).symm = tr (-k) := by
  apply Equiv.ext
  intro x
  apply (tr k).injective
  rw [Equiv.apply_symm_apply,tr_val,tr_val]; push_cast; ring

theorem rf_inv (k : ℤ) : (rf k).symm = rf k := by
  apply Equiv.ext
  intro x
  apply (rf k).injective
  rw [Equiv.apply_symm_apply,rf_val,rf_val]; ring

theorem tr_mono (k : ℤ) : StrictMono (tr k) := by
  intro a b h; rw [tr_val,tr_val]; linarith

theorem rf_anti (k : ℤ) : StrictAnti (rf k) := by
  intro a b h; rw [rf_val,rf_val]; linarith

theorem aligned_tr {m n k : ℤ} (he : n = m + 2*k) (h : ternary m = ternary n) :
    Aligned (tr k) (frame m) (frame n) := by
  intro x
  unfold frame; rw [h,tr_val]
  split <;> simp only [shift_val,flip_val,he] <;> push_cast <;> ring

theorem aligned_rf {m n k : ℤ} (he : n = 2*k - m) (h : ternary m = !ternary n) :
    Aligned (rf k) (frame m) (frame n) := by
  intro x
  unfold frame; rw [h,rf_val]
  cases ternary n <;> simp only [Bool.not_true,Bool.not_false,ite_true,ite_false,
    Bool.false_eq_true, ↓reduceIte,shift_val,flip_val,he] <;> push_cast <;> ring

def center (a b : ℝ) := ⌊a⌋ + ⌈b⌉

theorem center_tr (k : ℤ) (a b : ℝ) :
    center (tr k a) (tr k b) = center a b + 2*k := by
  rw [tr_val,tr_val,center,center,Int.floor_add_intCast,Int.ceil_add_intCast]; omega

theorem center_rf (k : ℤ) (a b : ℝ) :
    center (rf k b) (rf k a) = 2*k - center a b := by
  rw [rf_val,rf_val,center,center,sub_eq_add_neg,sub_eq_add_neg,add_comm (k:ℝ),
    add_comm (k:ℝ),Int.floor_add_intCast,Int.ceil_add_intCast,Int.floor_neg,Int.ceil_neg]
  omega

theorem close_center {a b x M : ℝ} (ha : |a-x| ≤ M) (hb : |b-x| ≤ M) :
    |(center a b : ℝ)/2 - x| ≤ M + 1 := by
  obtain ⟨al,ar⟩ := abs_le.mp ha
  obtain ⟨bl,br⟩ := abs_le.mp hb
  unfold center; push_cast
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one a,Int.le_ceil b],
    by linarith [Int.floor_le a,Int.ceil_lt_add_one b]⟩

theorem straight_back {r : ℕ} {a b : ℤ} (h : Straight ternary r a b) :
    Straight ternary r b a := ⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩

theorem reverse_back {r : ℕ} {a b : ℤ} (h : Reversed ternary r a b) :
    Reversed ternary r b a := by
  refine ⟨h.1.symm,fun i hi => ?_⟩
  have e := h.2 (-i) (by omega)
  rw [show a + -i = a-i by omega,show b - -i = b+i by omega] at e
  rw [e,Bool.not_not]

theorem straight_near {r s : ℕ} {a b m k : ℤ} (e : Straight ternary r a b)
    (hk : b = a+2*k) (h : (m-a).natAbs + s ≤ r) :
    Straight ternary s m (m+2*k) := by
  refine ⟨by omega,fun i hi => ?_⟩
  have t := e.2 (m-a+i) (by omega)
  rw [show a+(m-a+i) = m+i by omega,show b+(m-a+i) = m+2*k+i by omega] at t
  exact t

theorem reverse_near {r s : ℕ} {a b m k : ℤ} (e : Reversed ternary r a b)
    (hk : b = 2*k-a) (h : (m-a).natAbs + s ≤ r) :
    Reversed ternary s m (2*k-m) := by
  refine ⟨by omega,fun i hi => ?_⟩
  have t := e.2 (m-a+i) (by omega)
  rw [show a+(m-a+i) = m+i by omega,show b-(m-a+i) = 2*k-m-i by omega] at t
  exact t

theorem close_grid {a m : ℤ} {N : ℕ} {M : ℝ} (h : |(m:ℝ)/2 - a/2| ≤ M)
    (u : 2*M ≤ (N:ℝ)) : (m-a).natAbs ≤ N := by
  obtain ⟨l,k⟩ := abs_le.mp h
  have p : -(N:ℤ) ≤ m-a := by exact_mod_cast (show -(N:ℝ) ≤ m-a by linarith)
  have q : m-a ≤ (N:ℤ) := by exact_mod_cast (show (m:ℝ)-a ≤ N by linarith)
  omega

#print axioms aligned_tr
#print axioms aligned_rf
end K2180.Inflation

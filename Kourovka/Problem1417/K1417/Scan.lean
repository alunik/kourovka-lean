import K1417.Base
import K1417.ScanVal
import Mathlib.Data.Set.Finite.Basic

/-! Integer characters of the Magnus kernel obtained by scanning free words. -/

namespace K1417
open scoped commutatorElement

namespace Scan

/-- Shifting the height, without recording any letter. -/
def shift (a : ℤ) : Val := ⟨a, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- At height 1 record U. At height m+2 record V. -/
def record (m : ℕ) : Val :=
  ⟨0, fun h => if h = 1 then 1 else 0, fun h => if h = (m : ℤ) + 2 then 1 else 0,
   fun _ => 0⟩

def step (m i : ℕ) : Val :=
  if i = 1 then shift 1 else if i = 2 then record m else 1

def eval (n m : ℕ) : F n →* Val := FreeGroup.lift fun i => step m i.val

@[simp] theorem eval_X (n m : ℕ) : eval n m (X n) = 1 := by
  simp [eval, X, step]

@[simp] theorem eval_Y (n m : ℕ) : eval n m (Y n) = shift 1 := by
  simp [eval, Y, step]

@[simp] theorem eval_Z (n m : ℕ) : eval n m (Z n) = record m := by
  simp [eval, Z, step]

def flat : Subgroup Val where
  carrier := {a | a.height = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.height = 0 at ha
    change b.height = 0 at hb
    change (a * b).height = 0
    simp [ha, hb]
  inv_mem' {a} ha := by
    change a.height = 0 at ha
    change a⁻¹.height = 0
    simp [ha]

variable {n m : ℕ}

theorem first (f : F n →* Val) :
    Subgroup.derivedSeries (F n) 1 ≤ flat.comap f := by
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
  intro a _ b _
  change (f ⁅a, b⁆).height = 0
  rw [map_commutatorElement]
  exact Val.height_comm _ _

theorem second (f : F n →* Val) :
    Subgroup.derivedSeries (F n) 2 ≤ Val.central.comap f := by
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
  intro a ha b hb
  change f ⁅a, b⁆ ∈ Val.central
  rw [map_commutatorElement]
  exact Val.comm_central (first f ha) (first f hb)

/-- Each displacement of a kernel automorphism has a central scan. -/
theorem displacement (f : F n →* Val) (g : K n) (w : F n) :
    f (w⁻¹ * g.val w) ∈ Val.central := second f (g.property w)

/-- On a commutator of zero-height inputs the two central errors cancel.
The equalizer subgroup then gives invariance on the entire second derived group. -/
theorem fixed (f : F n →* Val) (g : K n) :
    Subgroup.derivedSeries (F n) 2 ≤ (f.comp g.val.toMonoidHom).eqLocus f := by
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
  intro a ha b hb
  change f (g.val ⁅a, b⁆) = f ⁅a, b⁆
  rw [map_commutatorElement, map_commutatorElement, map_commutatorElement]
  have hh := Val.comm_eq (a := f a) (b := f b) (first f ha) (first f hb)
    (displacement f g a) (displacement f g b)
  simpa only [map_mul, map_inv, mul_inv_cancel_left] using hh

theorem eval_central (m : ℕ) (g : K n) :
    eval n m (g.val (X n)) ∈ Val.central := by
  simpa using displacement (eval n m) g (X n)

theorem eval_comp (m : ℕ) (g f : K n) :
    eval n m ((g * f).val (X n)) =
      eval n m (g.val (X n)) * eval n m (f.val (X n)) := by
  have h : eval n m (g.val ((X n)⁻¹ * f.val (X n))) =
      eval n m ((X n)⁻¹ * f.val (X n)) :=
    fixed (eval n m) g (f.property (X n))
  simp only [map_mul, map_inv, eval_X, inv_one, one_mul] at h
  exact inv_mul_eq_iff_eq_mul.mp h

theorem height_independent (k m : ℕ) (w : F n) :
    (eval n k w).height = (eval n m w).height := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    simp only [eval, FreeGroup.lift_apply_of, step]
    split_ifs <;> rfl
  | inv_of i ih => simp [ih]
  | mul a b ha hb => simp [ha, hb]

/-- A fixed word, at every fixed starting height, eventually records no V.
The (2,3) and (1,3) entries therefore vanish simultaneously. -/
theorem bounded (w : F n) (h : ℤ) :
    ∃ N : ℕ, ∀ k ≥ N, (eval n k w).right h = 0 ∧ (eval n k w).top h = 0 := by
  induction w using FreeGroup.induction_on generalizing h with
  | one => exact ⟨0, by simp⟩
  | of i =>
    refine ⟨h.toNat, ?_⟩
    intro k hk
    have ht : h ≠ (k : ℤ) + 2 := by omega
    simp only [eval, FreeGroup.lift_apply_of, step]
    split_ifs <;> simp [record, shift, ht]
  | inv_of i ih =>
    obtain ⟨N, hN⟩ := ih (h - (eval n 0 (FreeGroup.of i)).height)
    refine ⟨N, ?_⟩
    intro k hk
    obtain ⟨hr, ht⟩ := hN k hk
    simp only [map_inv, Val.right_inv, Val.top_inv, height_independent k 0, hr, ht]
    simp
  | mul a b ha hb =>
    obtain ⟨M, hM⟩ := ha h
    obtain ⟨N, hN⟩ := hb (h + (eval n 0 a).height)
    refine ⟨max M N, ?_⟩
    intro k hk
    obtain ⟨har, hat⟩ := hM k (le_trans (le_max_left _ _) hk)
    obtain ⟨hbr, hbt⟩ := hN k (le_trans (le_max_right _ _) hk)
    simp [height_independent k 0, har, hat, hbr, hbt]

theorem shift_pow (d : ℕ) : shift 1 ^ d = shift (d : ℤ) := by
  induction d with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ d ih =>
    rw [pow_succ, ih]
    ext <;> simp [shift]

theorem eval_u (n m d : ℕ) :
    eval n m (u n d) = shift (d : ℤ) * record m * (shift (d : ℤ))⁻¹ * (record m)⁻¹ := by
  simp only [u, map_mul, map_inv, map_pow, eval_Y, eval_Z, shift_pow]

theorem eval_u_height (n m d : ℕ) : (eval n m (u n d)).height = 0 := by
  rw [eval_u]
  exact Val.height_comm (shift (d : ℤ)) (record m)

theorem eval_u_left (n m d : ℕ) :
    (eval n m (u n d)).left 0 = if d = 1 then 1 else 0 := by
  simp [eval_u, shift, record]

theorem eval_u_right (n m d : ℕ) :
    (eval n m (u n d)).right 0 = if d = m + 2 then 1 else 0 := by
  have hn : (0 : ℤ) ≠ (m : ℤ) + 2 := by omega
  have hd : ((d : ℤ) = (m : ℤ) + 2) ↔ d = m + 2 := by omega
  simp [eval_u, shift, record, hd, hn]

theorem eval_tail (n m k : ℕ) :
    (eval n k (tailWord n m)).top 0 = if k = m then 1 else 0 := by
  rw [tailWord, map_commutatorElement, Val.comm_top (eval_u_height _ _ _) (eval_u_height _ _ _)]
  have h : 1 ≠ k + 2 := by omega
  simp [eval_u_left, eval_u_right, h, eq_comm]

end Scan

/-- The (1,3) entry obtained from the image of the distinguished generator. -/
def chi (n m : ℕ) : K n →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd ((Scan.eval n m (g.val (X n))).top 0)
  map_one' := by
    change Multiplicative.ofAdd ((Scan.eval n m (X n)).top 0) = 1
    rw [Scan.eval_X]
    rfl
  map_mul' g f := by
    have hc := Scan.eval_central m g
    apply congrArg Multiplicative.ofAdd
    rw [Scan.eval_comp, Scan.Val.top_mul, hc.1, hc.2.1]
    simp

theorem chi_finite (n : ℕ) (g : K n) : Set.Finite {m | chi n m g ≠ 1} := by
  obtain ⟨N, hN⟩ := Scan.bounded (g.val (X n)) 0
  apply (Set.finite_lt_nat N).subset
  intro m hm
  change m < N
  by_contra! h
  apply hm
  change Multiplicative.ofAdd ((Scan.eval n m (g.val (X n))).top 0) = 1
  rw [(hN m h).2]
  rfl

theorem chi_tail (n m k : ℕ) (g : K n) (hg : g.val (X n) = X n * tailWord n m) :
    chi n k g = if k = m then Multiplicative.ofAdd 1 else 1 := by
  change Multiplicative.ofAdd ((Scan.eval n k (g.val (X n))).top 0) = _
  rw [hg, map_mul, Scan.eval_X, one_mul, Scan.eval_tail]
  split <;> rfl

end K1417

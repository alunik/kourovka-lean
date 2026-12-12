import Arnautov.Group
import Arnautov.Scalars

/-!
The subgroups defining the neighbourhood bases. We use the action on the affine
space throughout, so the translation part of g is its value at zero.
-/
noncomputable section
namespace Arnautov

def L : Subgroup G where
  carrier := {g | g.val 0 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    exact (congrArg g.val (show h.val 0 = 0 from hh)).trans hg
  inv_mem' := by
    intro g hg
    exact g.val.symm_apply_eq.mpr (Eq.symm hg)

def F : Subgroup G where
  carrier := {g | ∀ v, f (g.val v) = f v}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh v
    exact (hg (h.val v)).trans (hh v)
  inv_mem' := by
    intro g hg v
    have hv := hg (g.val.symm v)
    rw [g.val.apply_symm_apply] at hv
    exact hv.symm

/-- The functional changes by an additive constant in the specified subgroup. -/
def shifted (D' : AddSubgroup ℚ) : Subgroup G where
  carrier := {g | ∃ q ∈ D', ∀ v, f (g.val v) = f v + q}
  one_mem' := ⟨0, D'.zero_mem, fun v => (add_zero (f v)).symm⟩
  mul_mem' := by
    rintro g h ⟨p, hp, gp⟩ ⟨q, hq, hq'⟩
    refine ⟨q + p, D'.add_mem hq hp, fun v => ?_⟩
    change f (g.val (h.val v)) = _
    rw [gp, hq', add_assoc]
  inv_mem' := by
    rintro g ⟨q, hq, he⟩
    refine ⟨-q, D'.neg_mem hq, fun v => ?_⟩
    have hv := he (g.val.symm v)
    rw [g.val.apply_symm_apply] at hv
    exact (eq_sub_of_add_eq hv.symm).trans (sub_eq_add_neg _ _)

def B (n : ℕ) : Subgroup G := A n ⊓ L
def H (n : ℕ) : Subgroup G := B n ⊓ F
def K (k n : ℕ) : Subgroup G := A n ⊓ shifted (D k)

theorem H_le_K (k n : ℕ) : H n ≤ K k n := by
  intro g hg
  exact ⟨hg.1.1, 0, (D k).zero_mem, fun v => (hg.2 v).trans (add_zero _).symm⟩

theorem K_step (k n : ℕ) : K (k + 1) n ≤ K k n := by
  rintro g ⟨ha, q, hq, he⟩
  exact ⟨ha, q, D_step k hq, he⟩

/-- Single-coordinate translations. -/
def tr (n : ℕ) (q : ℚ) : G :=
  ⟨AffineEquiv.constVAdd ℚ V (Finsupp.single n q), n+1, by
    constructor
    · intro i hi x
      have hni : n ≠ i := Nat.ne_of_lt (show n < i from hi)
      change (Finsupp.single n q + x) i = x i
      simp [hni]
    · intro i _
      rfl⟩

theorem tr_A (n : ℕ) (q : ℚ) : tr n q ∈ A n := by
  constructor
  · intro i hi x
    have hni : n ≠ i := Nat.ne_of_gt (show i < n from hi)
    change (Finsupp.single n q + x) i = x i
    simp [hni]
  · intro i _
    rfl

theorem tr_value (n : ℕ) (q : ℚ) (v : V) : f ((tr n q).val v) = f v + q := by
  change f (Finsupp.single n q + v) = _
  rw [map_add, ← Finsupp.smul_single_one]
  change f (q • e n) + f v = _
  rw [map_smul, f_e, smul_eq_mul, mul_one, add_comm]

theorem tr_zero (n : ℕ) (q : ℚ) : f ((tr n q).val 0) = q := by
  rw [tr_value, map_zero, zero_add]

theorem tr_not_L (n : ℕ) {q : ℚ} (hq : q ≠ 0) : tr n q ∉ L := by
  intro h
  exact hq ((tr_zero n q).symm.trans ((congrArg f (show (tr n q).val 0 = 0 from h)).trans
    (map_zero f)))

theorem tr_K (k n : ℕ) : tr n (2 ^ k) ∈ K k n :=
  ⟨tr_A _ _, 2 ^ k, generator_mem k, tr_value _ _⟩

theorem tr_not_K_next (k n : ℕ) : tr n (2 ^ k) ∉ K (k+1) 0 := by
  rintro ⟨_, q, hq, he⟩
  have h := he 0
  rw [tr_zero, map_zero, zero_add] at h
  exact generator_out k (h.symm ▸ hq)

instance : Infinite G := by
  apply Infinite.of_injective (fun i : ℕ => tr 0 (i : ℚ))
  intro i j hij
  have h := congrArg (fun g : G => f (g.val 0)) hij
  change f ((tr 0 (i : ℚ)).val 0) = f ((tr 0 (j : ℚ)).val 0) at h
  rw [tr_zero, tr_zero] at h
  exact Nat.cast_injective (R := ℚ) h

end Arnautov

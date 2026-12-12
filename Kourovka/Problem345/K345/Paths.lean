import K345.Basic
import K345.PathsDecomp

namespace K345
open Matrix
open scoped commutatorElement

variable {n : ℕ} {S V : Subgroup (MU n)} {a i j b : Fin n} {A B : ℤ} {s : MU n}

private theorem below_diag (hu : Upper s) (hai : a < i) : s.val i a = 0 := by
  have h := hu i a hai.le
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hai.ne', sub_zero] at h

/-- All the factors of the column correction are available in the larger group. -/
private theorem column_correction (hu : Upper s) (hai : a < i)
    (hA : ∀ r, r ≤ a → HasT V r i A) :
    ∃ p ∈ V, p.val = 1 + s.val * single a i A := by
  apply decompose
  · intro r c hcr
    by_cases hc : c = i
    · subst c
      rw [mul_single_apply_same, below_diag hu (lt_of_lt_of_le hai hcr), zero_mul]
    · exact mul_single_apply_of_ne _ _ _ _ _ hc _
  · intro r c hrc
    by_cases hc : c = i
    · subst c
      rw [mul_single_apply_same]
      by_cases hr : r ≤ a
      · exact (hA r hr).int_mul hrc _
      · rw [below_diag hu (lt_of_not_ge hr), zero_mul]
        exact hasT_zero _ _ _
    · rw [mul_single_apply_of_ne _ _ _ _ _ hc _]
      exact hasT_zero _ _ _

private theorem column_comm {p : MU n} (hu : Upper s) (hai : a < i)
    (hp : p.val = 1 + s.val * single a i A) :
    (⁅s⁻¹,p⁆).val = 1 + (single a i A * s.val - s.val * single a i A) := by
  let E := single a i A
  have h1 : E * s.val * E = 0 := by
    unfold E
    rw [single_mul_mul_single, below_diag hu hai, mul_zero, zero_mul, single_zero]
  have h2 : E * (s.val * s.val) * E = 0 := by
    have h := below_diag (upper_mul hu hu) hai
    rw [Units.val_mul] at h
    unfold E
    rw [single_mul_mul_single, h, mul_zero, zero_mul, single_zero]
  have hz : (E * s.val - s.val * E) * (s.val * E) = 0 := by
    rw [sub_mul, ← mul_assoc (E * s.val) s.val E, mul_assoc E s.val s.val, h2,
      mul_assoc s.val E (s.val * E), ← mul_assoc E s.val E, h1, mul_zero, sub_zero]
  have hc : (s⁻¹).val * p.val * s.val = (1 + (E * s.val - s.val * E)) * p.val := by
    change p.val = 1 + s.val * E at hp
    rw [hp, mul_add, mul_one, ← mul_assoc (s⁻¹).val s.val E, Units.inv_mul, one_mul,
      add_mul, Units.inv_mul, add_mul, one_mul, mul_add, mul_one, hz]
    abel
  rw [commutatorElement_def, inv_inv, Units.val_mul, Units.val_mul, Units.val_mul,
    hc, mul_assoc, Units.mul_inv, mul_one]

private theorem comm_of_normalizing
    (hn : ∀ x ∈ V, ∀ y ∈ S, x*y*x⁻¹ ∈ S) {x y : MU n} (hx : x ∈ S) (hy : y ∈ V) :
    ⁅x,y⁆ ∈ S := by
  rw [commutatorElement_def, mul_assoc x y, mul_assoc x]
  exact S.mul_mem hx (hn y hy _ (S.inv_mem hx))

/-- Extract the selected entry of a matrix in a normal subgroup using a column
correction on the left and one transvection on the right. -/
theorem sandwich (_hSV : S ≤ V) (hn : ∀ x ∈ V, ∀ y ∈ S, x*y*x⁻¹ ∈ S)
    (hs : s ∈ S) (hu : Upper s) (hai : a < i) (hij : i < j) (hjb : j < b)
    (hA : ∀ r, r ≤ a → HasT V r i A) (hB : HasT V j b B) :
    HasT S a b (A * s.val i j * B) := by
  obtain ⟨p,hp,hp'⟩ := column_correction hu hai hA
  obtain ⟨q,hq,hq'⟩ := hB
  have hc := comm_of_normalizing hn (S.inv_mem hs) hp
  refine ⟨⁅⁅s⁻¹,p⁆,q⁆, comm_of_normalizing hn hc hq, ?_⟩
  have hab := (hai.trans hij).trans hjb
  have hz : single j b B * (single a i A * s.val - s.val * single a i A) = 0 := by
    rw [mul_sub, ← mul_assoc, single_mul_single_of_ne _ _ _ _ hab.ne' _, zero_mul,
      ← mul_assoc, single_mul_mul_single, below_diag hu hab, mul_zero, zero_mul,
      single_zero, sub_zero]
  rw [mat_comm_of_mul_zero (column_comm hu hai hp') hq' hz
    (single_mul_single_of_ne _ _ _ _ hjb.ne' _), sub_mul, single_mul_mul_single,
    mul_assoc s.val, single_mul_single_of_ne _ _ _ _ hij.ne _, mul_zero, sub_zero]

end K345

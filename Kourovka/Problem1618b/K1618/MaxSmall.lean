import Mathlib

/-! A proper convex normal subgroup from a dominated generator. -/
namespace K1618.MaxQuot

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

private theorem mabs_prod_le (a b : G) : |a*b|ₘ ≤ max |a|ₘ |b|ₘ ^ 2 := by
  have ha := mabs_le'.mp (le_max_left |a|ₘ |b|ₘ)
  have hb := mabs_le'.mp (le_max_right |a|ₘ |b|ₘ)
  rw [sq, mabs_le', mul_inv_rev]
  exact ⟨mul_le_mul' ha.1 hb.1, mul_le_mul' hb.2 ha.2⟩

private theorem conj_mabs (t x : G) :
    |MulAut.conj t x|ₘ = MulAut.conj t |x|ₘ := by
  have hm : Monotone (MulAut.conj t) := by
    intro a b hab
    exact mul_le_mul_left (mul_le_mul_right hab t) t⁻¹
  rcases le_total 1 x with h|h
  · have h' : 1 ≤ MulAut.conj t x := by simpa using (hm h)
    rw [mabs_of_one_le h', mabs_of_one_le h]
  · have h' : MulAut.conj t x ≤ 1 := by simpa using (hm h)
    rw [mabs_of_le_one h', mabs_of_le_one h, map_inv]

private theorem conj_small (t x : G) (k : ℕ) :
    |x|ₘ ^ k < |t|ₘ ↔ |t*x*t⁻¹|ₘ ^ k < |t|ₘ := by
  have hm : StrictMono (MulAut.conj t) := by
    intro a b hab
    exact mul_lt_mul_left (mul_lt_mul_right hab t) t⁻¹
  have he : MulAut.conj t |t|ₘ = |t|ₘ := by rw [← conj_mabs, MulAut.conj_apply, mul_inv_cancel_right]
  rw [← MulAut.conj_apply, conj_mabs, ← map_pow]
  simpa only [he] using (hm.lt_iff_lt (a := |x|ₘ ^ k) (b := |t|ₘ)).symm

/-- The elements dominated by the shift, in the given order. -/
def small (t : G) (ht : 1 < |t|ₘ) : Subgroup G where
  carrier := {x | ∀ k : ℕ, |x|ₘ ^ k < |t|ₘ}
  one_mem' := by intro k; simpa using ht
  inv_mem' := by intro x hx k; simpa using hx k
  mul_mem' := by
    intro a b ha hb k
    apply lt_of_le_of_lt (pow_le_pow_left' (mabs_prod_le a b) k)
    rw [← pow_mul]
    rcases le_total |a|ₘ |b|ₘ with h|h
    · rw [max_eq_right h]
      exact hb _
    · rw [max_eq_left h]
      exact ha _

theorem small_convex (t : G) (ht : 1 < |t|ₘ) :
    Set.OrdConnected (small t ht : Set G) := by
  constructor
  intro a ha b hb x hx k
  have hbound : |x|ₘ ≤ max |a|ₘ |b|ₘ := by
    apply mabs_le'.mpr
    constructor
    · exact hx.2.trans ((le_mabs_self b).trans (le_max_right _ _))
    · exact (inv_le_inv_iff.mpr hx.1).trans
        ((mabs_le'.mp (le_max_left |a|ₘ |b|ₘ)).2)
  apply lt_of_le_of_lt (pow_le_pow_left' hbound k)
  rcases le_total |a|ₘ |b|ₘ with h|h
  · rw [max_eq_right h]
    exact hb _
  · rw [max_eq_left h]
    exact ha _

theorem small_normal {h t : G} (ht : 1 < |t|ₘ)
    (hg : Subgroup.closure {h,t} = ⊤) (hh : h ∈ small t ht) :
    (small t ht).Normal := by
  have hle : Subgroup.closure {h,t} ≤ Subgroup.normalizer (small t ht : Set G) := by
    apply (Subgroup.closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨Subgroup.le_normalizer hh, Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro x
    exact forall_congr' (conj_small t x)
  rw [hg] at hle
  constructor
  intro x hx g
  exact (Subgroup.mem_normalizer_iff.mp (hle (Subgroup.mem_top g)) x).mp hx

theorem small_proper {t : G} (ht : 1 < |t|ₘ) : small t ht ≠ ⊤ := by
  intro he
  have h : t ∈ small t ht := he.symm ▸ Subgroup.mem_top t
  exact lt_irrefl |t|ₘ (by simpa using h 1)

end K1618.MaxQuot

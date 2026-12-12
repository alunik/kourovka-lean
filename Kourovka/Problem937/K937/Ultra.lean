import K937.Basic
open Filter
namespace K937.Ultra
noncomputable section
abbrev U := (hyperfilter ℕ).toFilter
theorem large {i : ℕ} : ∀ᶠ n in U, i ≤ n :=
  (eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop

variable (D : ℕ → DV)
def bd : Subring (∀ n, (D n).K) where
  carrier := {x | ∃ i : ℤ, ∀ᶠ n in U, (D n).Ge (x n) i}
  zero_mem' := ⟨0, Eventually.of_forall fun n => (D n).ge_zero _⟩
  one_mem' := ⟨0, Eventually.of_forall fun n => Or.inr (le_of_eq (D n).one.symm)⟩
  neg_mem' := by
    rintro x ⟨i,h⟩
    exact ⟨i, h.mono fun n hn => by simpa using hn⟩
  add_mem' := by
    rintro x y ⟨i,h⟩ ⟨j,k⟩
    refine ⟨min i j, ?_⟩
    filter_upwards [h,k] with n hn kn
    exact (D n).ge_add ((D n).ge_mono hn (min_le_left _ _)) ((D n).ge_mono kn (min_le_right _ _))
  mul_mem' := by
    rintro x y ⟨i,h⟩ ⟨j,k⟩
    refine ⟨i+j, ?_⟩
    filter_upwards [h,k] with n hn kn
    exact (D n).ge_mul hn kn

def small : Ideal (bd D) where
  carrier := {x | ∀ i : ℤ, ∀ᶠ n in U, (D n).Ge (x.val n) i}
  zero_mem' := fun i => Eventually.of_forall fun n => (D n).ge_zero _
  add_mem' := by
    intro x y hx hy i
    filter_upwards [hx i,hy i] with n hn kn
    exact (D n).ge_add hn kn
  smul_mem' := by
    intro x y hy i
    obtain ⟨j,hj⟩ := x.property
    filter_upwards [hj,hy (i-j)] with n hn kn
    exact (D n).ge_mono ((D n).ge_mul hn kn) (by omega)

abbrev Q := (bd D) ⧸ (small D)
abbrev mk := Ideal.Quotient.mk (small D)
theorem zero_iff (x : bd D) : mk D x = 0 ↔ ∀ i : ℤ, ∀ᶠ n in U, (D n).Ge (x.val n) i :=
  Ideal.Quotient.eq_zero_iff_mem (I := small D) (a := x)

theorem eq_iff (x y : bd D) : mk D x = mk D y ↔
    ∀ i : ℤ, ∀ᶠ n in U, (D n).Ge (x.val n - y.val n) i := by
  rw [← sub_eq_zero, ← map_sub, zero_iff]
  rfl

theorem exists_order (x : bd D) (h : mk D x ≠ 0) :
    ∃ i : ℤ, ∀ᶠ n in U, x.val n ≠ 0 ∧ (D n).v (x.val n) = i := by
  rw [Ne, zero_iff] at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hk : ∀ᶠ n in U, ¬(D n).Ge (x.val n) j := Ultrafilter.eventually_not.mpr hj
  obtain ⟨l,hl⟩ := x.property
  have hv : ∀ᶠ n in U, ∃ i ∈ Set.Ico l j, x.val n ≠ 0 ∧ (D n).v (x.val n) = i := by
    filter_upwards [hk,hl] with n hn hp
    unfold DV.Ge at hn hp
    exact ⟨_, ⟨hp.resolve_left (not_or.mp hn).1, lt_of_not_ge (not_or.mp hn).2⟩,
      (not_or.mp hn).1, rfl⟩
  obtain ⟨i,_,hi⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Ico l j)).mp hv
  exact ⟨i,hi⟩

theorem fieldQ : IsField (Q D) where
  exists_pair_ne := by
    refine ⟨1,0,?_⟩
    rw [← map_one (mk D), Ne, zero_iff]
    intro h
    obtain ⟨n,hn⟩ := (h 1).exists
    change (D n).Ge 1 1 at hn
    simp [DV.Ge] at hn
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    intro hx
    obtain ⟨i,hi⟩ := exists_order D x hx
    let y : bd D := ⟨fun n => (x.val n)⁻¹, -i, by
      filter_upwards [hi] with n hn
      exact Or.inr (by rw [(D n).inv hn.1, hn.2])⟩
    refine ⟨mk D y, ?_⟩
    change mk D x * mk D y = 1
    rw [← map_mul, ← map_one (mk D), eq_iff]
    intro j
    filter_upwards [hi] with n hn
    change (D n).Ge (x.val n * (x.val n)⁻¹ - 1) j
    rw [mul_inv_cancel₀ hn.1, sub_self]
    exact (D n).ge_zero _

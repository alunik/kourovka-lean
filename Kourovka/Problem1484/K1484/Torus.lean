import K1484.TorusWidth
import K1484.TorusUnits

noncomputable section

namespace K1484
namespace Quantum

theorem coeff_term (p : P) (a : K) : coeff (term p a) = Finsupp.single p a := rfl
theorem coeff_one : coeff 1 = Finsupp.single 0 1 := rfl
theorem coeff_add (f g : R) : coeff (f + g) = coeff f + coeff g := rfl
theorem coeff_sub (f g : R) : coeff (f - g) = coeff f - coeff g := rfl

theorem x_square : valR X ^ 2 = term (e₁ + e₁) 1 := by
  rw [pow_two, valX, term_mul]
  simp [twist, e₁]

theorem y_target : 0 ∈ (coeff (1 + valR Y)).support := by
  rw [Finsupp.mem_support_iff, coeff_add, valY, coeff_term, coeff_one]
  simp [e₂, Prod.ext_iff]

theorem x_target : 0 ∈ (coeff (1 - valR X ^ 2)).support := by
  rw [Finsupp.mem_support_iff, coeff_sub, x_square, coeff_term, coeff_one]
  simp [e₁, Prod.ext_iff]

theorem nodiv (r : R) : (1 + valR X) * r ≠ 1 + valR Y := by
  intro he
  have hr : r ≠ 0 := by
    intro h
    have hy := y_target
    rw [← he, h, mul_zero] at hy
    exact (Finsupp.mem_support_iff.mp hy) rfl
  obtain ⟨j,hj⟩ := has_term hr
  have hz : ∀ k ∈ (coeff ((1 + valR X) * r)).support, AddMonoidHom.fst ℤ ℤ k = 0 := by
    intro k hk
    change k.1 = 0
    rw [he, coeff_add, coeff_one, valY, coeff_term, Finsupp.mem_support_iff] at hk
    by_contra hne
    have h0 : k ≠ 0 := fun h => hne (congrArg Prod.fst h)
    have h2 : k ≠ e₂ := fun h => hne (congrArg Prod.fst h)
    exact hk (by simp [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h2])
  have h0 : 0 ∈ (coeff (1 + valR X)).support := by
    rw [Finsupp.mem_support_iff, coeff_add, valX, coeff_term, coeff_one]
    simp [e₁, Prod.ext_iff]
  have h1 : e₁ ∈ (coeff (1 + valR X)).support := by
    rw [Finsupp.mem_support_iff, coeff_add, valX, coeff_term, coeff_one]
    simp [e₁, Prod.ext_iff]
  have a : (0 : ℤ) + j.1 = 0 := weight_zero _ hz h0 hj
  have b : (1 : ℤ) + j.1 = 0 := weight_zero _ hz h1 hj
  omega

theorem expand (f : R) : f = ∑ i ∈ (coeff f).support, term i (coeff f i) :=
  (Finsupp.sum_single (coeff f)).symm

theorem x_left (i : P) (x : K) : valR X * term i x = term (i + e₁) x := by
  rw [valX, term_mul, add_comm e₁ i]
  simp [twist, e₁]

theorem x_right (i : P) (x : K) :
    term i x * valR X = term (i + e₁) (x * (-1 : K) ^ i.2) := by
  rw [valX, term_mul]
  simp [twist, e₁]

theorem homogeneous (f g : R) (he : f * g = 1 - valR X ^ 2) :
    valR X * f = f * valR X ∨ valR X * f = -(f * valR X) := by
  have hg : g ≠ 0 := by
    intro h
    have hx := x_target
    rw [← he, h, mul_zero] at hx
    exact (Finsupp.mem_support_iff.mp hx) rfl
  obtain ⟨j,hj⟩ := has_term hg
  have hz : ∀ k ∈ (coeff (f * g)).support, AddMonoidHom.snd ℤ ℤ k = 0 := by
    intro k hk
    change k.2 = 0
    rw [he, coeff_sub, coeff_one, x_square, coeff_term, Finsupp.mem_support_iff] at hk
    by_contra hne
    have h0 : k ≠ 0 := fun h => hne (congrArg Prod.snd h)
    have h2 : k ≠ e₁ + e₁ := fun h => hne (by rw [h]; simp [e₁])
    exact hk (by simp [Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h2])
  have hw (i : P) (hi : i ∈ (coeff f).support) : i.2 = - j.2 := by
    have h : i.2 + j.2 = 0 := weight_zero _ hz hi hj
    omega
  have hs : (-1 : K) ^ (-j.2) = 1 ∨ (-1 : K) ^ (-j.2) = -1 := by
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  rw [expand f, Finset.mul_sum, Finset.sum_mul]
  rcases hs with h | h
  · left
    apply Finset.sum_congr rfl
    intro i hi
    rw [x_left, x_right, hw i hi, h, mul_one]
  · right
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [x_left, x_right, hw i hi, h, mul_neg_one, term_neg, neg_neg]

def data : TorusData H where
  X := X
  Y := Y
  anti := anti
  dich := dich
  central := central
  nodiv := nodiv
  homogeneous := homogeneous

end Quantum

theorem exists_torus :
    ∃ (R : Type) (_ : Ring R) (_ : IsDomain R) (_ : CharP R 3) (H : Subgroup Rˣ),
      Nonempty (TorusData H) :=
  ⟨Quantum.R, inferInstance, inferInstance, inferInstance, Quantum.H, ⟨Quantum.data⟩⟩

end K1484

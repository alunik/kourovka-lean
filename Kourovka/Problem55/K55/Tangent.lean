import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Linearizing a commutative group of unipotent elements modulo the square
of the augmentation ideal. The ambient ring is the rationalized action algebra. -/

noncomputable section
set_option autoImplicit false
namespace K55.Tangent

variable {A R : Type*} [Group A] [CommRing R] (ρ : A →* R)

def J : Ideal R := Ideal.span (Set.range fun a => ρ a - 1)

lemma mem_J (a : A) : ρ a - 1 ∈ J ρ :=
  Ideal.subset_span ⟨a,rfl⟩

lemma J_nilpotent [IsNoetherianRing R] (hu : ∀ a, IsNilpotent (ρ a - 1)) :
    IsNilpotent (J ρ) := by
  apply (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact mem_nilradical.mpr (hu a)

abbrev Space := R ⧸ ((J ρ)^2 : Ideal R)

def delta (a : A) : Space ρ := Ideal.Quotient.mk ((J ρ)^2) (ρ a - 1)

@[simp] lemma delta_one : delta ρ 1 = 0 := by
  simp [delta]

lemma delta_mul (a b : A) : delta ρ (a*b) = delta ρ a + delta ρ b := by
  unfold delta
  rw [← map_add, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, map_mul]
  rw [show ρ a * ρ b - 1 - (ρ a - 1 + (ρ b - 1)) = (ρ a - 1) * (ρ b - 1) by ring,
      pow_two]
  exact Ideal.mul_mem_mul (mem_J ρ a) (mem_J ρ b)

def additive : Additive A →+ Space ρ where
  toFun a := delta ρ a.toMul
  map_zero' := delta_one ρ
  map_add' a b := delta_mul ρ a.toMul b.toMul

lemma delta_nonzero [IsNoetherianRing R] (hu : ∀ a, IsNilpotent (ρ a - 1))
    (hρ : ∃ a, ρ a ≠ 1) : ∃ a, delta ρ a ≠ 0 := by
  by_contra! h
  have hle : J ρ ≤ J ρ ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h a)
  have hp (n : ℕ) : J ρ ≤ J ρ ^ (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      rw [pow_two] at hle
      exact hle.trans (Ideal.mul_mono ih le_rfl)
  obtain ⟨n, hn⟩ := J_nilpotent ρ hu
  have hb := hp n
  rw [pow_succ, hn, zero_mul] at hb
  obtain ⟨a, ha⟩ := hρ
  exact ha (sub_eq_zero.mp (show ρ a - 1 = 0 from (Ideal.mem_bot.mp (hb (mem_J ρ a)))))

lemma map_J (e : R ≃+* R) (g : A ≃* A) (h : ∀ a, e (ρ a) = ρ (g a)) :
    (J ρ).map (e : R →+* R) = J ρ := by
  unfold J
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨g a, by simp [h]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨ρ (g.symm a) - 1, ⟨g.symm a,rfl⟩, by simp [h]⟩

def induced (e : R ≃+* R) (g : A ≃* A) (h : ∀ a, e (ρ a) = ρ (g a)) :
    Space ρ ≃+* Space ρ :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_pow, map_J ρ e g h])

lemma induced_delta (e : R ≃+* R) (g : A ≃* A) (h : ∀ a, e (ρ a) = ρ (g a)) (a : A) :
    induced ρ e g h (delta ρ a) = delta ρ (g a) := by
  unfold induced delta
  rw [Ideal.quotientEquiv_mk, map_sub, map_one, h]

end K55.Tangent

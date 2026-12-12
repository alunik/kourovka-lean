import Mathlib

/-!
# Leading coefficients in a filtered Lie algebra

The filtration need only be a tail of the ambient algebra. Specifying one
basis vector modulo the next submodule at each level suffices. Neither
completeness nor a choice of expansions into infinite series is required.
-/

namespace Kourovka1490.Spectral

structure FilteredBasis (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] where
  level : ℕ → Submodule K L
  e : ℕ → L
  anti : Antitone level
  mem : ∀ i, e i ∈ level i
  out : ∀ i, e i ∉ level (i+1)
  split : ∀ i (x : L), x ∈ level i → ∃ a : K, x - a • e i ∈ level (i+1)

namespace FilteredBasis

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Congruence modulo the next level, allowing a zero coefficient. -/
def Lead (F : FilteredBasis K L) (i : ℕ) (x : L) (a : K) : Prop :=
  x - a • F.e i ∈ F.level (i+1)

/-- Uniform lower bound on the excess bracket order over the sum of indices. -/
def Order (F : FilteredBasis K L) (D : ℕ) : Prop :=
  ∀ i j (x y : L), x ∈ F.level i → y ∈ F.level j → ⁅x,y⁆ ∈ F.level (i+j+D)

/-- A filtered derivation whose leading action is a nonzero scalar times a shift. -/
structure Shift (F : FilteredBasis K L) (k : ℕ) (f : L →ₗ[K] L) (a : K) : Prop where
  nonzero : a ≠ 0
  deriv : ∀ x y, f ⁅x,y⁆ = ⁅f x,y⁆ + ⁅x,f y⁆
  order : ∀ i (x : L), x ∈ F.level i → f x ∈ F.level (i+k)
  basis : ∀ i, F.Lead (i+k) (f (F.e i)) a

variable {F : FilteredBasis K L} {i j k D : ℕ} {a b d : K} {x y : L}

theorem lead_basis (F : FilteredBasis K L) (i : ℕ) : F.Lead i (F.e i) 1 := by
  simp [Lead]

theorem lead_zero (F : FilteredBasis K L) (i : ℕ) : F.Lead i 0 0 := by
  simp [Lead]

theorem Lead.mem (hx : F.Lead i x a) : x ∈ F.level i := by
  have h : x - a • F.e i ∈ F.level i := F.anti (Nat.le_succ i) hx
  simpa using (F.level i).add_mem h ((F.level i).smul_mem a (F.mem i))

theorem Lead.unique (hx : F.Lead i x a) (hy : F.Lead i x b) : a = b := by
  by_contra hn
  have h : (a-b) • F.e i ∈ F.level (i+1) := by
    rw [sub_smul, show a • F.e i - b • F.e i = (x-b • F.e i) - (x-a • F.e i) by abel]
    exact (F.level (i+1)).sub_mem hy hx
  have h' := (F.level (i+1)).smul_mem (a-b)⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hn), one_smul] at h'
  exact F.out i h'

theorem Lead.add (hx : F.Lead i x a) (hy : F.Lead i y b) : F.Lead i (x+y) (a+b) := by
  unfold Lead
  rw [add_smul, add_sub_add_comm]
  exact (F.level _).add_mem hx hy

theorem Lead.neg (hx : F.Lead i x a) : F.Lead i (-x) (-a) := by
  unfold Lead
  rw [neg_smul, show -x - -(a • F.e i) = -(x-a • F.e i) by abel]
  exact (F.level _).neg_mem hx

theorem Lead.map {f : L →ₗ[K] L} (hx : F.Lead i x a) (hf : F.Shift k f b) :
    F.Lead (i+k) (f x) (a*b) := by
  have h := hf.order (i+1) (x-a • F.e i) hx
  rw [show i+1+k = i+k+1 by omega, map_sub, map_smul] at h
  have h' := (F.level (i+k+1)).smul_mem a (hf.basis i)
  rw [smul_sub, smul_smul] at h'
  unfold Lead
  simpa only [sub_add_sub_cancel] using (F.level (i+k+1)).add_mem h h'

theorem Lead.bracket (hx : F.Lead i x a) (hy : F.Lead j y b) (ho : F.Order D)
    (hc : F.Lead (i+j+D) ⁅F.e i,F.e j⁆ d) : F.Lead (i+j+D) ⁅x,y⁆ (a*b*d) := by
  have h₁ := ho (i+1) j _ _ hx hy.mem
  have h₂ := ho i (j+1) _ _ (F.mem i) hy
  rw [show i+1+j+D = i+j+D+1 by omega] at h₁
  rw [show i+(j+1)+D = i+j+D+1 by omega] at h₂
  let U := F.level (i+j+D+1)
  have h := U.add_mem (U.add_mem h₁ (U.smul_mem a h₂)) (U.smul_mem (a*b) hc)
  change ⁅x,y⁆ - (a*b*d) • F.e (i+j+D) ∈ U
  rw [show ⁅x,y⁆ - (a*b*d) • F.e (i+j+D) =
      (⁅x-a • F.e i,y⁆ + a • ⁅F.e i,y-b • F.e j⁆) +
      (a*b) • (⁅F.e i,F.e j⁆ - d • F.e (i+j+D)) by
    simp only [sub_lie, lie_sub, smul_lie, lie_smul, smul_sub, smul_smul]
    abel]
  exact h

/-- Coefficients for the bracket before passing to any spectral decomposition. -/
def Coeffs (F : FilteredBasis K L) (D : ℕ) (c : ℕ → ℕ → K) : Prop :=
  ∀ i j, F.Lead (i+j+D) ⁅F.e i,F.e j⁆ (c i j)

variable {c : ℕ → ℕ → K}

theorem Order.coeffs (ho : F.Order D) : ∃ c, F.Coeffs D c := by
  choose c hc using fun i j => F.split _ _ (ho i j _ _ (F.mem i) (F.mem j))
  exact ⟨c, hc⟩

theorem Coeffs.alternating (hc : F.Coeffs D c) (i j : ℕ) : c j i = -c i j := by
  have h := (hc i j).neg
  rw [lie_skew, Nat.add_comm i j] at h
  exact (hc j i).unique h

theorem Coeffs.recurrence {f : L →ₗ[K] L} (hc : F.Coeffs D c) (ho : F.Order D)
    (hf : F.Shift k f a) (i j : ℕ) : c i j = c (i+k) j + c i (j+k) := by
  have h := (hc i j).map hf
  rw [hf.deriv] at h
  have h₁ := (hf.basis i).bracket (F.lead_basis j) ho (hc (i+k) j)
  have h₂ := (F.lead_basis i).bracket (hf.basis j) ho (hc i (j+k))
  rw [show i+k+j+D = i+j+D+k by omega, mul_one] at h₁
  rw [show i+(j+k)+D = i+j+D+k by omega, one_mul] at h₂
  have he := h.unique (h₁.add h₂)
  rw [mul_comm (c i j), ← mul_add] at he
  exact mul_left_cancel₀ hf.nonzero he

private lemma cyclic_brackets (x y z : L) :
    ⁅⁅x,y⁆,z⁆ + ⁅⁅y,z⁆,x⁆ + ⁅⁅z,x⁆,y⁆ = 0 := by
  rw [← lie_skew ⁅x,y⁆ z, ← lie_skew ⁅y,z⁆ x, ← lie_skew ⁅z,x⁆ y,
      ← neg_add, ← neg_add, lie_jacobi, neg_zero]

theorem Coeffs.jacobi (hc : F.Coeffs D c) (ho : F.Order D) (i j r : ℕ) :
    c i j * c (i+j+D) r + c j r * c (j+r+D) i + c r i * c (r+i+D) j = 0 := by
  have h (p q t : ℕ) := (hc p q).bracket (F.lead_basis t) ho (hc (p+q+D) t)
  have h₁ := h i j r
  have h₂ := h j r i
  have h₃ := h r i j
  rw [show j+r+D+i+D = i+j+D+r+D by omega] at h₂
  rw [show r+i+D+j+D = i+j+D+r+D by omega] at h₃
  have he := (h₁.add h₂).add h₃
  rw [cyclic_brackets] at he
  simpa only [mul_one] using he.unique (F.lead_zero _)

end FilteredBasis
end Kourovka1490.Spectral

import Mathlib

/-!
# Probabilities on compact spaces

A mean is a normalized positive real linear functional on the continuous real-valued
functions. On compact Hausdorff spaces these are the Radon probabilities (Riesz
representation). Its topology is pointwise convergence on continuous test functions.
-/

noncomputable section
open Set Topology

namespace K2046

variable {X : Type*} [TopologicalSpace X]

/-- The order inequality is precisely positivity for an ℝ-linear functional. -/
def IsMean (m : C(X, ℝ) → ℝ) : Prop :=
  m 1 = 1 ∧ (∀ f g, m (f + g) = m f + m g) ∧
  (∀ (a : ℝ) f, m (a • f) = a * m f) ∧
  (∀ f g : C(X, ℝ), (∀ x, f x ≤ g x) → m f ≤ m g)

def Mean (X : Type*) [TopologicalSpace X] :=
  {m : C(X, ℝ) → ℝ // IsMean m}

namespace Mean

instance : CoeFun (Mean X) (fun _ => C(X, ℝ) → ℝ) := ⟨fun μ => μ.1⟩

instance : TopologicalSpace (Mean X) :=
  inferInstanceAs (TopologicalSpace {m : C(X, ℝ) → ℝ // IsMean m})

instance : T2Space (Mean X) :=
  inferInstanceAs (T2Space {m : C(X, ℝ) → ℝ // IsMean m})

@[ext] theorem ext {μ ν : Mean X} (h : ∀ f, μ f = ν f) : μ = ν :=
  Subtype.ext (funext h)

@[simp] theorem map_one (μ : Mean X) : μ 1 = 1 := μ.2.1

@[simp] theorem map_add (μ : Mean X) (f g : C(X, ℝ)) :
    μ (f + g) = μ f + μ g := μ.2.2.1 f g

@[simp] theorem map_smul (μ : Mean X) (a : ℝ) (f : C(X, ℝ)) :
    μ (a • f) = a * μ f := μ.2.2.2.1 a f

theorem mono (μ : Mean X) {f g : C(X, ℝ)} (h : ∀ x, f x ≤ g x) :
    μ f ≤ μ g := μ.2.2.2.2 _ _ h

def linear (μ : Mean X) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun := μ
  map_add' := μ.map_add
  map_smul' := μ.map_smul

@[simp] theorem linear_apply (μ : Mean X) (f : C(X, ℝ)) : μ.linear f = μ f := rfl

@[simp] theorem map_zero (μ : Mean X) : μ 0 = 0 := _root_.map_zero μ.linear

@[simp] theorem map_sub (μ : Mean X) (f g : C(X, ℝ)) :
    μ (f - g) = μ f - μ g := _root_.map_sub μ.linear f g

@[simp] theorem map_const (μ : Mean X) (c : ℝ) :
    μ (ContinuousMap.const X c) = c := by
  have h : ContinuousMap.const X c = c • (1 : C(X, ℝ)) := by ext; simp
  rw [h, map_smul, map_one, mul_one]

theorem nonneg (μ : Mean X) {f : C(X, ℝ)} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ f :=
  μ.map_zero ▸ μ.mono (f := 0) h

theorem continuous_eval (f : C(X, ℝ)) : Continuous (fun μ : Mean X => μ f) :=
  (continuous_apply f).comp continuous_subtype_val

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {m : Y → Mean X} :
    Continuous m ↔ ∀ f, Continuous fun y => m y f :=
  continuous_induced_rng.trans continuous_pi_iff

def dirac (x : X) : Mean X :=
  ⟨fun f => f x, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h x⟩

@[simp] theorem dirac_apply (x : X) (f : C(X, ℝ)) : dirac x f = f x := rfl

theorem continuous_dirac : Continuous (dirac : X → Mean X) :=
  continuous_iff.mpr fun f => f.continuous

instance [Nonempty X] : Nonempty (Mean X) := ‹Nonempty X›.map dirac

section Compact
variable [CompactSpace X]

theorem abs_le_norm (μ : Mean X) (f : C(X, ℝ)) : |μ f| ≤ ‖f‖ := by
  have h (x : X) : |f x| ≤ ‖f‖ := by simpa using f.norm_coe_le_norm x
  apply abs_le.mpr
  constructor
  · rw [← μ.map_const (-‖f‖)]
    exact μ.mono fun x => (abs_le.mp (h x)).1
  · rw [← μ.map_const ‖f‖]
    exact μ.mono fun x => (abs_le.mp (h x)).2

theorem continuous (μ : Mean X) : Continuous μ :=
  (μ.linear.mkContinuous 1 (by
    intro f
    simpa [Real.norm_eq_abs] using μ.abs_le_norm f)).continuous

instance : CompactSpace (Mean X) := by
  refine (isCompact_iff_compactSpace (s := {m : C(X, ℝ) → ℝ | IsMean m})).mp ?_
  refine (isCompact_pi_infinite (s := fun f : C(X, ℝ) => Set.Icc (-‖f‖) ‖f‖)
    (fun f => isCompact_Icc)).of_isClosed_subset ?_ ?_
  · change IsClosed {m : C(X, ℝ) → ℝ | IsMean m}
    simp only [IsMean, Set.ofPred_and, Set.ofPred_forall]
    have ev (f : C(X, ℝ)) : Continuous (fun m : C(X, ℝ) → ℝ => m f) :=
      continuous_apply f
    refine IsClosed.inter (isClosed_eq (ev 1) continuous_const) ?_
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun f => isClosed_iInter fun g => ?_
      exact isClosed_eq (ev (f + g)) ((ev f).add (ev g))
    · refine isClosed_iInter fun a => isClosed_iInter fun f => ?_
      exact isClosed_eq (ev (a • f)) ((continuous_const (y := a)).mul (ev f))
    · refine isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ => ?_
      exact isClosed_le (ev f) (ev g)
  · intro m hm f
    exact abs_le.mp (Mean.abs_le_norm ⟨m, hm⟩ f)

theorem dirac_injective [T2Space X] : Function.Injective (dirac : X → Mean X) := by
  intro x y h
  by_contra hne
  obtain ⟨f, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := X) (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr hne)
  have hxy : f x = f y := congrArg (fun μ : Mean X => μ f) h
  exact zero_ne_one ((show f x = (0 : ℝ) from h0 (mem_singleton x)).symm.trans
    (hxy.trans (h1 (mem_singleton y))))

end Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

def pull (g : G) (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => f (g • x), f.continuous.comp (continuous_const.smul continuous_id)⟩

@[simp] theorem pull_apply (g : G) (f : C(X, ℝ)) (x : X) : pull g f x = f (g • x) := rfl

def push (g : G) (μ : Mean X) : Mean X :=
  ⟨fun f => μ (pull g f), μ.map_one, fun f h => μ.map_add (pull g f) (pull g h),
    fun a f => μ.map_smul a (pull g f), fun _ _ h => μ.mono fun x => h (g • x)⟩

instance : MulAction G (Mean X) where
  smul := push
  one_smul μ := by
    apply ext
    intro f
    change μ (pull (1 : G) f) = μ f
    apply congrArg (fun F : C(X, ℝ) => μ F)
    ext
    simp
  mul_smul g h μ := by
    apply ext
    intro f
    change μ (pull (g * h) f) = μ (pull h (pull g f))
    apply congrArg (fun F : C(X, ℝ) => μ F)
    ext
    simp [mul_smul]

theorem smul_apply (g : G) (μ : Mean X) (f : C(X, ℝ)) :
    (g • μ) f = μ (pull g f) := rfl

@[simp] theorem smul_dirac (g : G) (x : X) : g • dirac x = dirac (g • x) := rfl

theorem continuous_push (g : G) : Continuous (fun μ : Mean X => g • μ) :=
  continuous_iff.mpr fun f => continuous_eval (pull g f)

theorem continuous_orbit [CompactSpace X] (μ : Mean X) :
    Continuous (fun g : G => g • μ) := by
  apply continuous_iff.mpr
  intro f
  let F : C(G × X, ℝ) := ⟨fun p => f (p.1 • p.2),
    f.continuous.comp (continuous_fst.smul continuous_snd)⟩
  exact μ.continuous.comp F.curry.continuous

end Mean

variable (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Every point has dense orbit. -/
def MinimalAction : Prop :=
  ∀ x : X, DenseRange (fun g : G => g • x)

/-- Every probability has a point mass in the closure of its orbit. -/
def StronglyProximal : Prop :=
  ∀ μ : Mean X, ∃ x : X, Mean.dirac x ∈ closure (Set.range (fun g : G => g • μ))

/-- A minimal strongly proximal action admitting a continuous equivariant
surjection onto every nonempty compact Hausdorff boundary action. -/
def UniversalBoundary : Prop :=
  MinimalAction G X ∧ StronglyProximal G X ∧
    ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
      [MulAction G Z] [ContinuousSMul G Z],
      MinimalAction G Z → StronglyProximal G Z →
      ∃ f : X → Z, Continuous f ∧ Function.Surjective f ∧
        ∀ (g : G) (x : X), f (g • x) = g • f x

end K2046

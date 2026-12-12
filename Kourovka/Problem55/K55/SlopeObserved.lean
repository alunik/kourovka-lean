import K55.SlopeBalance
import K55.ArrayAction

/-! Restriction of a nonzero local seminorm to a simple global space. -/

noncomputable section
set_option autoImplicit false

namespace K55
open Module Finset

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

structure GlobalWeight (w : SlopePlace K) (P Q : V ≃+ V) (t : Plane)
    extends Grid.Observed V where
  active : ∀ x, nonzero x ↔ x ≠ 0
  unit : ∀ (a : K), w.v a = 1 → ∀ x, val (a • x) = val x
  scalar : ∀ (a : K) (z : ℤ), a ≠ 0 → logWeight w.θ (w.v a) = z →
    ∀ x, x ≠ 0 → val (a • x) = val x + z
  left : ∀ x, x ≠ 0 → val (P x) = val x + t.1
  right : ∀ x, x ≠ 0 → val (Q x) = val x + t.2

def GlobalSimple (K : Type*) [Field K] [Module K V] (P Q : V ≃+ V) : Prop :=
  ∀ U : Submodule K V, (∀ x ∈ U, P x ∈ U) → (∀ x ∈ U, Q x ∈ U) → U = ⊥ ∨ U = ⊤

namespace SlopePlace
variable (w : SlopePlace K) (b : Basis ι K V)
    {P Q : V ≃+ V} {R S : SlopeOp w.FieldAt (ι → w.FieldAt)}
    (hR : ∀ x, R (w.coords b x) = w.coords b (P x))
    (hS : ∀ x, S (w.coords b x) = w.coords b (Q x))
    {t : Plane} (p : LogWeight R S w.θ t)

def radical : Submodule K V where
  carrier := { x | p.p (w.coords b x) = 0 }
  zero_mem' := by simp [p.zero]
  add_mem' := by
    intro x y hx hy
    change p.p (w.coords b (x+y)) = 0
    rw [map_add]
    exact le_antisymm ((p.add_le _ _).trans (max_le (le_of_eq hx) (le_of_eq hy))) (p.nonneg _)
  smul_mem' := by
    intro a x hx
    change p.p (w.coords b x) = 0 at hx
    change p.p (w.coords b (a • x)) = 0
    rw [coords_smul,p.smul,hx,mul_zero]

variable [Fintype ι]

lemma radical_ne_top : w.radical b p ≠ ⊤ := by
  intro ht
  have hz (i : ι) : p.p (w.coords b (b i)) = 0 := by
    change b i ∈ w.radical b p
    rw [ht]
    trivial
  obtain ⟨x,hx⟩ := p.exists_pos
  have hs (s : Finset ι) : p.p (∑ i ∈ s, x i • w.coords b (b i)) ≤ 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [p.zero]
    | @insert a s ha ih =>
      rw [sum_insert ha]
      refine (p.add_le _ _).trans (max_le ?_ ih)
      rw [p.smul,hz,mul_zero]
  have h := hs univ
  rw [w.expansion] at h
  exact hx.not_ge h

include hR hS in
lemma active (hs : GlobalSimple K P Q) (x : V) :
    0 < p.p (w.coords b x) ↔ x ≠ 0 := by
  have h1 : ∀ y ∈ w.radical b p, P y ∈ w.radical b p := by
    intro y hy
    change p.p (w.coords b y) = 0 at hy
    show p.p (w.coords b (P y)) = 0
    rw [← hR]
    exact le_antisymm (le_of_not_gt fun h ↦ hy.not_gt ((p.left_pos _).mp h)) (p.nonneg _)
  have h2 : ∀ y ∈ w.radical b p, Q y ∈ w.radical b p := by
    intro y hy
    change p.p (w.coords b y) = 0 at hy
    show p.p (w.coords b (Q y)) = 0
    rw [← hS]
    exact le_antisymm (le_of_not_gt fun h ↦ hy.not_gt ((p.right_pos _).mp h)) (p.nonneg _)
  have h := (hs _ h1 h2).resolve_right (w.radical_ne_top b p)
  constructor
  · rintro hx rfl
    simp [p.zero] at hx
  · intro hx
    refine lt_of_le_of_ne (p.nonneg _) fun he ↦ hx ?_
    have hx : x ∈ w.radical b p := he.symm
    rwa [h,Submodule.mem_bot] at hx

def globalWeight (hR : ∀ x, R (w.coords b x) = w.coords b (P x))
    (hS : ∀ x, S (w.coords b x) = w.coords b (Q x)) (hs : GlobalSimple K P Q) :
    GlobalWeight w P Q t where
  nonzero x := 0 < p.p (w.coords b x)
  val x := p.rounded (w.coords b x)
  add x y := by
    exact p.rounded_triangle w.neg (map_add (w.coords b) x y)
  active := w.active b hR hS p hs
  unit a ha x := by
    dsimp only [LogWeight.rounded]
    rw [w.coords_smul,p.smul,w.incl_norm,ha,one_mul]
  scalar a z ha hz x hx := by
    rw [w.coords_smul]
    exact p.rounded_smul _ ((map_ne_zero w.incl).mpr ha)
      (by rwa [w.incl_norm]) _ ((w.active b hR hS p hs x).mpr hx)
  left x hx := by
    rw [← hR]
    exact p.rounded_left _ ((w.active b hR hS p hs x).mpr hx)
  right x hx := by
    rw [← hS]
    exact p.rounded_right _ ((w.active b hR hS p hs x).mpr hx)

def pullGauge (g : SlopeGauge w.FieldAt (ι → w.FieldAt)) : Residue.Gauge w.v V where
  toFun x := g (w.coords b x)
  nonneg _ := g.nonneg _
  zero_iff x := by rw [g.zero_iff,map_eq_zero_iff _ (w.coords_inj b)]
  add_le x y := by rw [map_add]; exact g.add_le _ _
  smul a x := by rw [w.coords_smul,g.smul,w.incl_norm]

lemma pullGauge_bound (g : SlopeGauge w.FieldAt (ι → w.FieldAt)) (i : ι) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, w.pullGauge b g x ≤ 1 → w.v (b.coord i x) ≤ B := by
  obtain ⟨B,hB,hc⟩ := g.coordBound (LinearMap.proj i)
  refine ⟨B,hB,fun x hx ↦ ?_⟩
  rw [← w.incl_norm]
  exact (hc (w.coords b x)).trans (mul_le_of_le_one_right hB.le hx)

end SlopePlace
end K55

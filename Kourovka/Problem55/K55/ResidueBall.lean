import K55.ResidueGauge
import K55.ResidueBound

/-! Reduction of an invariant ball, keeping a finite module over the lower ring. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : Step K}

namespace Step
variable (D)

/-- The intersection of the original Laurent module with the closed unit ball. -/
def bounded (p : Gauge D.v V) (M : Submodule D.T V) : Submodule D.S V where
  carrier := {x | x ∈ M ∧ p x ≤ 1}
  zero_mem' := ⟨M.zero_mem, ((p.zero_iff _).mpr rfl).le.trans zero_le_one⟩
  add_mem' {x y} hx hy := ⟨M.add_mem hx.1 hy.1,
    (p.add_le _ _).trans (max_le hx.2 hy.2)⟩
  smul_mem' s x hx := by
    refine ⟨M.smul_mem (⟨s.val, D.inc s.property⟩ : D.T) hx.1, ?_⟩
    change p ((s : K) • x) ≤ 1
    rw [p.smul]
    exact (mul_le_of_le_one_left (p.nonneg _) (D.integral _ s.property)).trans hx.2

lemma bounded_finite [IsNoetherianRing D.S] [IsFractionRing D.S K]
    (p : Gauge D.v V) (M : Submodule D.T V) (hM : M.FG)
    {ι : Type*} [Finite ι] (b : Module.Basis ι K V)
    (h : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ x, p x ≤ 1 → D.v (b.coord i x) ≤ B) :
    Module.Finite D.S (D.bounded p M) := by
  apply D.finite_bounded b M hM (D.bounded p M) (fun _ hx => hx.1)
  intro i
  obtain ⟨B, hB, hb⟩ := h i
  exact ⟨B, hB, fun x hx => hb x hx.2⟩

end Step

/-- Constants of the Laurent extension, with the polynomial's value at zero. -/
structure Constants (D : Step K) (k : Type*) [Field k] [Algebra k K] where
  R : Subring k
  trivial : ∀ r : k, r ≠ 0 → D.v (algebraMap k K r) = 1
  mem : ∀ r ∈ R, algebraMap k K r ∈ D.S
  split : ∀ s ∈ D.S, ∃ r ∈ R, ∃ b ∈ D.S, s = algebraMap k K r + D.t * b

namespace Constants
variable {k : Type*} [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
  (C : Constants D k) (p : Gauge D.v V)

include C in
lemma smul_le (r : k) (x : V) : p (r • x) ≤ p x := by
  by_cases hr : r = 0
  · rw [hr, zero_smul, (p.zero_iff _).mpr rfl]
    exact p.nonneg _
  rw [← IsScalarTower.algebraMap_smul K, p.smul, C.trivial _ hr, one_mul]

/-- The adapted lattice viewed over the field of constants. -/
def ball : Submodule k V where
  carrier := {x | p x ≤ 1}
  zero_mem' := ((p.zero_iff _).mpr rfl).le.trans zero_le_one
  add_mem' hx hy := (p.add_le _ _).trans (max_le hx hy)
  smul_mem' r x hx := (C.smul_le p r x).trans hx

/-- The smaller ball of radius v(t). This is t times the unit ball. -/
def small : Submodule k (C.ball p) where
  carrier := {x | p x.val ≤ D.v D.t}
  zero_mem' := ((p.zero_iff 0).mpr rfl).le.trans D.t_pos.le
  add_mem' {x y} hx hy := (p.add_le x.val y.val).trans (max_le hx hy)
  smul_mem' r x hx := (C.smul_le p r x.val).trans hx

abbrev Space := C.ball p ⧸ C.small p

def reduce (x : V) (hx : p x ≤ 1) : C.Space p := Submodule.Quotient.mk ⟨x, hx⟩

lemma reduce_eq_zero {x : V} (hx : p x ≤ 1) :
    C.reduce p x hx = 0 ↔ p x ≤ D.v D.t := Submodule.Quotient.mk_eq_zero _

lemma reduce_zero (hz : p 0 ≤ 1) : C.reduce p 0 hz = 0 :=
  (C.reduce_eq_zero p hz).mpr (((p.zero_iff 0).mpr rfl).le.trans D.t_pos.le)

lemma reduce_add {x y : V} (hx : p x ≤ 1) (hy : p y ≤ 1) (h : p (x+y) ≤ 1) :
    C.reduce p (x+y) h = C.reduce p x hx + C.reduce p y hy := rfl

lemma reduce_smul (r : k) {x : V} (hx : p x ≤ 1) (h : p (r • x) ≤ 1) :
    C.reduce p (r • x) h = r • C.reduce p x hx := rfl

lemma reduce_coeff {s b : K} (hb : b ∈ D.S) {r : k}
    (hs : s = algebraMap k K r + D.t * b) {x : V} (hx : p x ≤ 1) (h : p (s • x) ≤ 1) :
    C.reduce p (s • x) h = r • C.reduce p x hx := by
  change (Submodule.Quotient.mk (⟨s • x, h⟩ : C.ball p) : C.Space p) =
    Submodule.Quotient.mk (r • (⟨x, hx⟩ : C.ball p))
  apply (Submodule.Quotient.eq _).mpr
  change p (s • x - r • x) ≤ D.v D.t
  rw [hs, add_smul, IsScalarTower.algebraMap_smul, add_sub_cancel_left,
    mul_smul, p.smul, p.smul]
  exact mul_le_of_le_one_right D.t_pos.le
    ((mul_le_of_le_one_left (p.nonneg _) (D.integral b hb)).trans hx)

variable (M : Submodule D.T V)

/-- The reduction of the bounded part of the original Laurent module. -/
def image : Submodule C.R (C.Space p) where
  carrier := {y | ∃ x ∈ M, ∃ hx : p x ≤ 1, C.reduce p x hx = y}
  zero_mem' := ⟨0, M.zero_mem, ((p.zero_iff 0).mpr rfl).le.trans zero_le_one, C.reduce_zero p _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hpx, rfl⟩ ⟨y, hy, hpy, rfl⟩
    exact ⟨_, M.add_mem hx hy, (p.add_le _ _).trans (max_le hpx hpy), rfl⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, hpx, rfl⟩
    refine ⟨(r : k) • x, ?_, (C.smul_le p _ _).trans hpx, rfl⟩
    rw [← IsScalarTower.algebraMap_smul K]
    exact M.smul_mem (⟨_, D.inc (C.mem _ r.property)⟩ : D.T) hx

theorem image_fg [Module.Finite D.S (D.bounded p M)] : (C.image p M).FG := by
  classical
  let f : D.bounded p M → C.Space p := fun x => C.reduce p x.val x.property.2
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := D.S) (M := D.bounded p M))
  refine ⟨s.image f, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_, x.property.1, x.property.2, rfl⟩
  · rintro _ ⟨x, hx, hpx, rfl⟩
    let z : D.bounded p M := ⟨x, hx, hpx⟩
    have hz : z ∈ Submodule.span D.S (s : Set (D.bounded p M)) := hs.symm ▸ Submodule.mem_top
    change f z ∈ _
    clear_value z
    induction hz using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
    | zero =>
      have hf : f 0 = 0 := C.reduce_zero p _
      rw [hf]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have hf : f (x+y) = f x + f y := rfl
      rw [hf]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      obtain ⟨r, hr, b, hb, e⟩ := C.split _ a.property
      have hf : f (a • x) = r • f x := C.reduce_coeff p hb e x.property.2 (a • x).property.2
      rw [hf]
      exact Submodule.smul_mem _ (⟨r,hr⟩ : C.R) hx

end Constants
end K55.Residue

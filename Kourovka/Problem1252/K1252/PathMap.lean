import K1252.PathCross
import K1252.PathPerturb

/-! Order isomorphisms and their analytic word paths. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

def phase (t : ℝ) : ℝ := min 1 (max 0 t)

theorem phase_mem (t : ℝ) : phase t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem phase_eq {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : phase t = t :=
  by rw [phase, max_eq_right h.1, min_eq_right h.2]

theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

def step (d : ℝ → ℝ) (t x : ℝ) := x + phase t * d x

namespace Controlled
variable {d : ℝ → ℝ} (hd : Controlled d)

include hd in
theorem step_analytic (t x : ℝ) : AnalyticAt ℝ (step d t) x :=
  analyticAt_id.add (analyticAt_const.mul (hd.analytic x))

include hd in
theorem step_deriv (t x : ℝ) :
    HasDerivAt (step d t) (1 + phase t * deriv d x) x :=
  (hasDerivAt_id' x).add ((hd.analytic x).differentiableAt.hasDerivAt.const_mul _)

include hd in
theorem step_pos (t x : ℝ) : 0 < 1 + phase t * deriv d x := by
  obtain ⟨k,hk,hm⟩ := hd.slope
  obtain ⟨hp,hu⟩ := phase_mem t
  by_cases h : 0 ≤ deriv d x
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp h)
  nlinarith [hm x]

include hd in
theorem step_strict (t : ℝ) : StrictMono (step d t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hd.step_deriv t x).deriv]
  exact hd.step_pos t x

include hd in
theorem step_joint : Continuous (fun q : ℝ × ℝ => step d q.1 q.2) :=
  continuous_snd.add ((phase_continuous.comp continuous_fst).mul
    ((continuous_iff_continuousAt.mpr (fun x => (hd.analytic x).continuousAt)).comp continuous_snd))

include hd in
theorem step_surjective (t : ℝ) : Function.Surjective (step d t) := by
  obtain ⟨M,hM⟩ := hd.bounded
  have hB (x : ℝ) : -M ≤ phase t * d x ∧ phase t * d x ≤ M := by
    rw [← abs_le,abs_mul,abs_of_nonneg (phase_mem t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (phase_mem t).2).trans (hM x)
  intro y
  have hp := (norm_nonneg (d y)).trans (hM y)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc
    (show y - M ≤ y + M by linarith)
    (show ContinuousOn (step d t) (Icc (y-M) (y+M)) from
      (continuous_iff_continuousAt.mpr (fun x => (hd.step_analytic t x).continuousAt)).continuousOn)
    (show y ∈ Icc (step d t (y-M)) (step d t (y+M)) by
      unfold step
      constructor
      · linarith [(hB (y-M)).2]
      · linarith [(hB (y+M)).1])
  exact ⟨x,hx⟩

def iso (hd : Controlled d) (t : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse (step d t) (hd.step_strict t)
    (Function.surjInv (hd.step_surjective t)) (Function.rightInverse_surjInv _)

theorem iso_apply (hd : Controlled d) (t x : ℝ) : hd.iso t x = x + phase t * d x := rfl

theorem iso_inverse_analytic (hd : Controlled d) (t x : ℝ) :
    AnalyticAt ℝ (hd.iso t).symm x := by
  apply ContDiffAt.analyticAt
  exact ((hd.iso t).toHomeomorph.contDiff_symm_deriv
    (f' := fun x => 1 + phase t * deriv d x)
    (fun x => (hd.step_pos t x).ne') (hd.step_deriv t)
    (contDiff_iff_contDiffAt.mpr (fun y => (hd.step_analytic t y).contDiffAt))).contDiffAt

theorem iso_inverse_joint (hd : Controlled d) :
    Continuous (fun q : ℝ × ℝ => (hd.iso q.1).symm q.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro x
  have hc : Continuous (fun q : ℝ × ℝ => hd.iso q.1 x) :=
    hd.step_joint.comp (continuous_fst.prodMk continuous_const)
  constructor
  · convert isOpen_lt hc continuous_snd using 1
    ext q
    change x < (hd.iso q.1).symm q.2 ↔ hd.iso q.1 x < q.2
    rw [← (hd.iso q.1).lt_iff_lt, OrderIso.apply_symm_apply]
  · convert isOpen_lt continuous_snd hc using 1
    ext q
    change (hd.iso q.1).symm q.2 < x ↔ q.2 < hd.iso q.1 x
    rw [← (hd.iso q.1).lt_iff_lt, OrderIso.apply_symm_apply]

end Controlled

variable {ι : Type} {d : ι → ℝ → ℝ}

def wordIso (hd : ∀ i, Controlled (d i)) (t : ℝ) (w : FreeGroup ι) : ℝ ≃o ℝ :=
  (FreeGroup.lift (fun i => MulOpposite.op ((hd i).iso t)) w).unop

def path (hd : ∀ i, Controlled (d i)) (t : ℝ) (w : FreeGroup ι) (x : ℝ) :=
  wordIso hd t w x

theorem path_action (hd : ∀ i, Controlled (d i)) (t : ℝ) : Action (path hd t) := by
  refine ⟨?_,?_,fun w => (wordIso hd t w).strictMono,fun w => (wordIso hd t w).continuous⟩
  · intro x
    rw [path,wordIso,map_one]
    rfl
  · intro u v x
    rw [path,wordIso,map_mul]
    rfl

theorem path_letter (hd : ∀ i, Controlled (d i)) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (i : ι) (x : ℝ) :
    path hd t (FreeGroup.of i) x = x + t * d i x := by
  rw [path, wordIso, FreeGroup.lift_apply_of]
  exact (hd i).iso_apply t x |>.trans (by rw [phase_eq ht])

theorem path_of (hd : ∀ i, Controlled (d i)) (t : ℝ) (i : ι) :
    path hd t (FreeGroup.of i) = (hd i).iso t := by
  funext x
  rw [path, wordIso, FreeGroup.lift_apply_of]
  rfl

theorem path_inv_of (hd : ∀ i, Controlled (d i)) (t : ℝ) (i : ι) :
    path hd t (FreeGroup.of i)⁻¹ = ((hd i).iso t).symm := by
  funext x
  rw [path, wordIso, map_inv, FreeGroup.lift_apply_of]
  rfl

theorem path_analytic (hd : ∀ i, Controlled (d i)) (t : ℝ) (w : FreeGroup ι) :
    AnalyticOnNhd ℝ (path hd t w) Set.univ := by
  induction w using FreeGroup.induction_on with
  | one =>
    intro x _
    rw [show path hd t 1 = id by exact funext (path_action hd t).one]
    exact analyticAt_id
  | of i =>
    rw [path_of]
    exact fun x _ => (hd i).step_analytic t x
  | inv_of i _ =>
    rw [path_inv_of]
    exact fun x _ => (hd i).iso_inverse_analytic t x
  | mul u v hu hv =>
    intro x _
    rw [show path hd t (u*v) = path hd t v ∘ path hd t u by
      exact funext ((path_action hd t).mul _ _)]
    exact (hv _ (mem_univ _)).comp (hu _ (mem_univ _))

theorem path_joint (hd : ∀ i, Controlled (d i)) (w : FreeGroup ι) :
    Continuous (fun q : ℝ × ℝ => path hd q.1 w q.2) := by
  induction w using FreeGroup.induction_on with
  | one =>
    simp only [fun t => (path_action hd t).one]
    exact continuous_snd
  | of i =>
    simp only [path_of]
    exact (hd i).step_joint
  | inv_of i _ =>
    simp only [path_inv_of]
    exact (hd i).iso_inverse_joint
  | mul u v hu hv =>
    simp only [fun t => (path_action hd t).mul]
    exact hv.comp (continuous_fst.prodMk hu)

end K1252.Path

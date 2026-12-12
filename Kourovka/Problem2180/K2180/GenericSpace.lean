import Mathlib

/-! Increasing automorphisms of the real line with their two-sided compact-open
topology. An explicit family of perturbations can move one point while eventually
fixing each other point. -/

noncomputable section
namespace K2180.Generic

open Topology Filter Set Function TopologicalSpace

abbrev Line := ℝ ≃o ℝ

def pairs : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  {p | LeftInverse p.2 p.1 ∧ RightInverse p.2 p.1 ∧ Monotone p.1}

theorem closed_pairs : IsClosed pairs := by
  have h₁ : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ x : ℝ, p.2 (p.1 x) = x} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_snd.eval
      (continuous_fst.eval continuous_const)) continuous_const
  have h₂ : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | ∀ x : ℝ, p.1 (p.2 x) = x} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_fst.eval
      (continuous_snd.eval continuous_const)) continuous_const
  have h₃ : IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | Monotone p.1} :=
    isClosed_monotone.preimage (continuous_pi fun _ => continuous_fst.eval continuous_const)
  exact h₁.inter (h₂.inter h₃)

abbrev Param := ↥pairs

instance : IsCompletelyMetrizableSpace Param := closed_pairs.isCompletelyMetrizableSpace

def Param.ofIso (f : Line) : Param :=
  ⟨(⟨f, f.continuous⟩, ⟨f.symm, f.symm.continuous⟩),
    f.symm_apply_apply, f.apply_symm_apply, f.monotone⟩

instance : Inhabited Param := ⟨Param.ofIso 1⟩

def Param.iso (f : Param) : Line where
  toFun := f.val.1
  invFun := f.val.2
  left_inv := f.property.1
  right_inv := f.property.2.1
  map_rel_iff' := (f.property.2.2.strictMono_of_injective f.property.1.injective).le_iff_le

theorem iso_apply_continuous : Continuous fun p : Param × ℝ => Param.iso p.1 p.2 :=
  continuous_fst.subtype_val.fst.eval continuous_snd

theorem iso_symm_apply_continuous :
    Continuous fun p : Param × ℝ => (Param.iso p.1).symm p.2 :=
  continuous_fst.subtype_val.snd.eval continuous_snd

def bump (x t y : ℝ) : ℝ := y + max 0 (t - |y - x| / 2)

lemma bump_strictMono (x t : ℝ) : StrictMono (bump x t) := by
  intro a b hab
  have h := abs_sub_le b a x
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  unfold bump
  rw [max_def 0 (t - |a - x| / 2)]
  split
  · linarith [le_max_right (0:ℝ) (t - |b - x| / 2)]
  · linarith [le_max_left (0:ℝ) (t - |b - x| / 2)]

lemma bump_bounds (x t y : ℝ) : y ≤ bump x t y ∧ bump x t y ≤ y + max 0 t := by
  unfold bump
  exact ⟨le_add_of_nonneg_right (le_max_left ..),
    add_le_add_right (max_le_max le_rfl (sub_le_self _ (by positivity))) _⟩

lemma bump_surj (x t : ℝ) : Surjective (bump x t) := by
  intro y
  have hc : Continuous (bump x t) := by unfold bump; fun_prop
  exact intermediate_value_univ (y - max 0 t) y hc
    ⟨by linarith [(bump_bounds x t (y - max 0 t)).2], (bump_bounds x t y).1⟩

def slide (x t : ℝ) : Line :=
  StrictMono.orderIsoOfSurjective _ (bump_strictMono x t) (bump_surj x t)

lemma slide_moves (x t : ℝ) (ht : 0 < t) : slide x t x ≠ x := by
  change bump x t x ≠ x
  simp [bump, max_eq_right ht.le, ht.ne']

lemma slide_fixes {x y : ℝ} (hy : y ≠ x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), slide x t y = y := by
  have hp : 0 < |y - x| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hy))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hp)] with t ht
  change t < _ at ht
  change bump x t y = y
  rw [bump, max_eq_left (sub_nonpos.mpr ht.le), add_zero]

lemma slide_dist (x t y : ℝ) (ht : 0 < t) : dist y (slide x t y) ≤ t := by
  have hb := bump_bounds x t y
  rw [max_eq_right ht.le] at hb
  change dist y (bump x t y) ≤ t
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb.1)]
  linarith [hb.2]

def asMap (f : Line) : C(ℝ, ℝ) := ⟨f, f.continuous⟩

lemma tendsto_close (s : ℝ → Line) (hs : ∀ t : ℝ, 0 < t → ∀ y, dist y (s t y) ≤ t) :
    Tendsto (fun t => asMap (s t)) (𝓝[>] (0:ℝ)) (𝓝 (ContinuousMap.id ℝ)) := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun _ _ =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with t ht ht' y _
  exact (hs t ht y).trans_lt ht'

def moved (f : Param) (x t : ℝ) : Param :=
  Param.ofIso ((slide x t).trans (Param.iso f))

lemma moved_tendsto (f : Param) (x : ℝ) :
    Tendsto (moved f x) (𝓝[>] (0:ℝ)) (𝓝 f) := by
  have hf := tendsto_close (slide x) (fun t ht y => slide_dist x t y ht)
  have hg := tendsto_close (fun t => (slide x t).symm) (by
    intro t ht y
    have h := slide_dist x t ((slide x t).symm y) ht
    rw [OrderIso.apply_symm_apply, dist_comm] at h
    exact h)
  apply tendsto_subtype_rng.mpr
  exact ((ContinuousMap.continuous_postcomp f.val.1).continuousAt.tendsto.comp hf).prodMk_nhds
    ((ContinuousMap.continuous_precomp f.val.2).continuousAt.tendsto.comp hg)

end K2180.Generic

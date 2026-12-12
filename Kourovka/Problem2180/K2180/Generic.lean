import K2180.GenericSpace

/-! A bridge at a generic input for an increasing parameter. Constants may be
arbitrary open partial homeomorphisms of the line, of either orientation. -/

noncomputable section
namespace K2180.Generic
open Topology Filter Set Function TopologicalSpace
open scoped Classical

variable {κ ι : Type}

abbrev Env (ι : Type) := ι → Param
abbrev Point (ι : Type) := Env ι × ℝ
abbrev Chart := OpenPartialHomeomorph ℝ ℝ
abbrev Arrow (ι : Type) := OpenPartialHomeomorph (Point ι) (Point ι)

def useVar (i : ι) : Point ι ≃ₜ Point ι where
  toFun p := (p.1, Param.iso (p.1 i) p.2)
  invFun p := (p.1, (Param.iso (p.1 i)).symm p.2)
  left_inv p := Prod.ext rfl ((Param.iso (p.1 i)).symm_apply_apply _)
  right_inv p := Prod.ext rfl ((Param.iso (p.1 i)).apply_symm_apply _)
  continuous_toFun := by
    have h : Continuous fun p : Point ι => (p.1 i,p.2) :=
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact continuous_fst.prodMk (iso_apply_continuous.comp h)
  continuous_invFun := by
    have h : Continuous fun p : Point ι => (p.1 i,p.2) :=
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact continuous_fst.prodMk (iso_symm_apply_continuous.comp h)

inductive Code (κ ι : Type) where
  | nil
  | fixed (a : κ)
  | vary (i : ι)
  | rev (w : Code κ ι)
  | join (v w : Code κ ι)
  deriving Countable

def Code.run (C : κ → Chart) : Code κ ι → Arrow ι
  | .nil => OpenPartialHomeomorph.refl _
  | .fixed a => (OpenPartialHomeomorph.refl _).prod (C a)
  | .vary i => (useVar i).toOpenPartialHomeomorph
  | .rev w => (w.run C).symm
  | .join v w => (v.run C).trans (w.run C)

/-- Joint genericity of the parameters and the chosen point. -/
def Regular (C : κ → Chart) (f : Env ι) (x : ℝ) : Prop :=
  ∀ w : Code κ ι, (f,x) ∈ (w.run C).source → w.run C (f,x) = (f,x) →
    ∀ᶠ p in 𝓝 (f,x), w.run C p = p

/-- Vary just one parameter by a slide concentrated at one input. -/
def varyAt (f : Env ι) (i : ι) (x t : ℝ) : Env ι :=
  fun j => if j = i then moved (f j) x t else f j

lemma varyAt_tendsto (f : Env ι) (i : ι) (x : ℝ) :
    Tendsto (varyAt f i x) (𝓝[>] (0:ℝ)) (𝓝 f) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : j = i
  · simp only [varyAt, ite_eq_left h]
    exact moved_tendsto _ _
  · simp only [varyAt, ite_eq_right h]
    exact tendsto_const_nhds

lemma varyAt_moves (f : Env ι) (i : ι) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Param.iso (varyAt f i x t i) x ≠ Param.iso (f i) x := by
  rw [varyAt, ite_eq_left rfl]
  exact (Param.iso (f i)).injective.ne (slide_moves x t ht)

lemma varyAt_fixes (f : Env ι) {i j : ι} {x y : ℝ} (h : j ≠ i ∨ y ≠ x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Param.iso (varyAt f i x t j) y = Param.iso (f j) y := by
  by_cases hij : j = i
  · filter_upwards [slide_fixes (h.resolve_left (not_not.mpr hij))] with t ht
    simp only [varyAt, ite_eq_left hij]
    exact congrArg (Param.iso (f j)) ht
  · simp [varyAt, hij]

def Stable (C : κ → Chart) (f : Env ι) (i : ι) (x y : ℝ) : Prop :=
  ∃ w : Code κ ι, (f,x) ∈ (w.run C).source ∧ w.run C (f,x) = (f,y) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), (w.run C) (varyAt f i x t, x) = (varyAt f i x t, y) ∧
      (varyAt f i x t,x) ∈ (w.run C).source

variable {C : κ → Chart} {f : Env ι} {i j : ι} {x y z : ℝ}

theorem stable_self (C : κ → Chart) (f : Env ι) (i : ι) (x : ℝ) :
    Stable C f i x x :=
  ⟨.nil, mem_univ _, rfl, Eventually.of_forall fun _ => ⟨rfl, mem_univ _⟩⟩

theorem not_stable_image (hg : Regular C f x) (i : ι) :
    ¬ Stable C f i x (Param.iso (f i) x) := by
  rintro ⟨w, hw, he, he'⟩
  have hs : (f,x) ∈ ((w.run C).trans (useVar i).toOpenPartialHomeomorph.symm).source :=
    ⟨hw, mem_univ _⟩
  have hr : ((w.run C).trans (useVar i).toOpenPartialHomeomorph.symm) (f,x) = (f,x) := by
    rw [OpenPartialHomeomorph.trans_apply, he]
    exact (useVar i).symm_apply_apply (f,x)
  have ret := hg (.join w (.rev (.vary i))) hs hr
  have tend := (varyAt_tendsto f i x).prodMk_nhds (tendsto_const_nhds (x := x))
  obtain ⟨t, ⟨ht, ⟨hwt, _⟩⟩, hp⟩ :=
    (((tend.eventually ret).and he').and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  change (useVar i).symm (w.run C (varyAt f i x t,x)) = _ at ht
  rw [hwt] at ht
  exact varyAt_moves f i x hp (congrArg Prod.snd ((useVar i).symm_apply_eq.mp ht).symm)

lemma stable_step (h : Stable C f i x y) (u : Code κ ι)
    (hs : (f,y) ∈ (u.run C).source) (he : u.run C (f,y) = (f,z))
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), u.run C (varyAt f i x t,y) = (varyAt f i x t,z) ∧
      (varyAt f i x t,y) ∈ (u.run C).source) :
    Stable C f i x z := by
  obtain ⟨w, hw, hw', hwt⟩ := h
  refine ⟨.join w u, ⟨hw, ?_⟩, ?_, ?_⟩
  · change w.run C (f,x) ∈ (u.run C).source
    rwa [hw']
  · change u.run C (w.run C (f,x)) = _
    rwa [hw']
  · filter_upwards [hwt, hp] with t hwt' ht
    refine ⟨?_, hwt'.2, ?_⟩
    · change u.run C (w.run C _) = _
      rw [hwt'.1, ht.1]
    · change w.run C _ ∈ (u.run C).source
      rw [hwt'.1]
      exact ht.2

lemma stable_step_iff (u : Code κ ι)
    (hs : (f,y) ∈ (u.run C).source) (he : u.run C (f,y) = (f,z))
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), u.run C (varyAt f i x t,y) = (varyAt f i x t,z) ∧
      (varyAt f i x t,y) ∈ (u.run C).source) :
    Stable C f i x y ↔ Stable C f i x z := by
  refine ⟨fun h => stable_step h u hs he hp, fun h => stable_step h (.rev u) ?_ ?_ ?_⟩
  · rw [← he]
    exact (u.run C).map_source hs
  · rw [← he]
    exact (u.run C).left_inv hs
  · filter_upwards [hp] with t ht
    rw [← ht.1]
    exact ⟨(u.run C).left_inv ht.2, (u.run C).map_source ht.2⟩

/-- A binary potential valid simultaneously on the entire expanded graph. -/
def height (C : κ → Chart) (f : Env ι) (i : ι) (x y : ℝ) : ℤ := by
  classical
  exact if Stable C f i x y then 0 else 1

theorem height_binary (C : κ → Chart) (f : Env ι) (i : ι) (x y : ℝ) :
    height C f i x y = 0 ∨ height C f i x y = 1 := by
  unfold height
  split <;> simp

lemma height_fixed (a : κ) (hy : y ∈ (C a).source) :
    height C f i x (C a y) = height C f i x y := by
  have hs : Stable C f i x y ↔ Stable C f i x (C a y) :=
    stable_step_iff (.fixed a) ⟨mem_univ _, hy⟩ rfl
      (Eventually.of_forall fun _ => ⟨rfl, mem_univ _, hy⟩)
  simp [height, hs]

theorem height_variable (hg : Regular C f x) (i j : ι) (y : ℝ) :
    height C f i x (Param.iso (f j) y) - height C f i x y =
      if j = i ∧ y = x then 1 else 0 := by
  classical
  by_cases h : j = i ∧ y = x
  · obtain ⟨rfl, rfl⟩ := h
    simp [height, stable_self, not_stable_image hg]
  · have hs : Stable C f i x y ↔ Stable C f i x (Param.iso (f j) y) :=
      stable_step_iff (.vary j) (mem_univ _) rfl
        ((varyAt_fixes f (not_and_or.mp h)).mono fun _ he =>
          ⟨Prod.ext rfl he, mem_univ _⟩)
    simp [height, h, hs]

end K2180.Generic

import Rychkov.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Module.BigOperators

set_option autoImplicit false

namespace Rychkov

universe u v
variable {I : Type u} {A : Type v} [AddCommGroup A]

/-- Finite additivity on all subsets, including the empty set condition. -/
def FinitelyAdditive (μ : Set I → A) : Prop :=
  μ ∅ = 0 ∧ ∀ s t : Set I, Disjoint s t → μ (s ∪ t) = μ s + μ t

open scoped Classical in
/-- The integer indicator of a set has finite range. -/
noncomputable def indicator (s : Set I) : bounded I :=
  ⟨fun i => if i ∈ s then 1 else 0, by
    refine ((Set.finite_singleton (0 : ℤ)).insert 1).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s <;> simp [hi]⟩

/-- Restriction to indicators is finitely additive. -/
theorem indicator_additive (m : bounded I →+ A) :
    FinitelyAdditive (fun s => m (indicator s)) := by
  classical
  constructor
  · have h : indicator (∅ : Set I) = 0 := by
      apply Subtype.ext
      funext i
      simp [indicator]
    exact (congrArg m h).trans (map_zero m)
  · intro s t hst
    have h : indicator (s ∪ t) = indicator s + indicator t := by
      apply Subtype.ext
      funext i
      change (indicator (s ∪ t)).val i = (indicator s).val i + (indicator t).val i
      by_cases hs : i ∈ s
      · have ht : i ∉ t := Set.disjoint_left.mp hst hs
        simp [indicator, hs, ht]
      · simp [indicator, hs]
    exact (congrArg m h).trans (map_add m _ _)

private noncomputable def values (f : bounded I) : Finset ℤ :=
  (show (Set.range f.val).Finite from f.property).toFinset

private theorem mem_values (f : bounded I) (a : ℤ) :
    a ∈ values f ↔ ∃ i, f.val i = a := Set.Finite.mem_toFinset _

/-- Sum of the function values weighted by the measures of their fibers. -/
noncomputable def fiberSum (μ : Set I → A) (f : bounded I) : A :=
  ∑ a ∈ values f, a • μ {i | f.val i = a}

variable {μ : Set I → A}

private theorem partition_sum {B : Type} (hμ : FinitelyAdditive μ) (p : I → B)
    (q : I → Prop) (T : Finset B) :
    μ {i | p i ∈ T ∧ q i} = ∑ t ∈ T, μ {i | p i = t ∧ q i} := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hμ.1]
  | @insert t T ht ih =>
    have h : {i | p i ∈ insert t T ∧ q i} =
        {i | p i = t ∧ q i} ∪ {i | p i ∈ T ∧ q i} := by
      ext i
      simp [or_and_right]
    have hd : Disjoint {i | p i = t ∧ q i} {i | p i ∈ T ∧ q i} := by
      apply Set.disjoint_left.mpr
      intro i hi hj
      exact ht (hi.1 ▸ hj.1)
    rw [h, hμ.2 _ _ hd, ih, Finset.sum_insert ht]

/-- A partition finer than the fibers gives the same sum. -/
private theorem fiberSum_refine {B : Type} (hμ : FinitelyAdditive μ) (f : bounded I)
    (p : I → B) (T : Finset B) (hp : ∀ i, p i ∈ T)
    (w : B → ℤ) (hw : ∀ i, f.val i = w (p i)) :
    fiberSum μ f = ∑ t ∈ T, w t • μ {i | p i = t} := by
  classical
  have he (a : ℤ) : μ {i | f.val i = a} = ∑ t ∈ T, μ {i | p i = t ∧ f.val i = a} := by
    simpa [hp] using partition_sum hμ p (fun i => f.val i = a) T
  unfold fiberSum
  simp_rw [he, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (w t)]
  · have h : {i | p i = t ∧ f.val i = w t} = {i | p i = t} := by
      apply Set.ext
      exact fun i => ⟨fun hi => hi.1, fun hi => ⟨hi, (hw i).trans (congrArg w hi)⟩⟩
    rw [h]
  · intro a _ ha
    have h : {i | p i = t ∧ f.val i = a} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      exact ha (hi.2.symm.trans ((hw i).trans (congrArg w hi.1)))
    rw [h, hμ.1, smul_zero]
  · intro hn
    have h : {i | p i = t ∧ f.val i = w t} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      exact hn ((mem_values f _).mpr ⟨i, hi.2⟩)
    rw [h, hμ.1, smul_zero]

private theorem fiberSum_add (hμ : FinitelyAdditive μ) (f g : bounded I) :
    fiberSum μ (f + g) = fiberSum μ f + fiberSum μ g := by
  let p (i : I) := (f.val i, g.val i)
  let T := (values f) ×ˢ (values g)
  have hp (i : I) : p i ∈ T :=
    Finset.mem_product.mpr ⟨(mem_values f _).mpr ⟨i, rfl⟩, (mem_values g _).mpr ⟨i, rfl⟩⟩
  rw [fiberSum_refine hμ (f + g) p T hp (fun t => t.1 + t.2) (fun _ => rfl),
    fiberSum_refine hμ f p T hp Prod.fst (fun _ => rfl),
    fiberSum_refine hμ g p T hp Prod.snd (fun _ => rfl)]
  simp [add_smul, Finset.sum_add_distrib]

/-- Extend a finitely additive set function by summing over finite fibers. -/
noncomputable def finiteSumHom (hμ : FinitelyAdditive μ) : bounded I →+ A where
  toFun := fiberSum μ
  map_zero' := by
    have h := fiberSum_add hμ (0 : bounded I) 0
    rw [zero_add] at h
    exact add_left_cancel (show fiberSum μ 0 + fiberSum μ 0 = fiberSum μ 0 + 0 by
      rw [add_zero]
      exact h.symm)
  map_add' := fiberSum_add hμ

@[simp]
theorem finiteSumHom_indicator (hμ : FinitelyAdditive μ) (s : Set I) :
    finiteSumHom hμ (indicator s) = μ s := by
  classical
  let f := indicator s
  have hp (i : I) : f.val i ∈ ({0, 1} : Finset ℤ) := by
    by_cases hi : i ∈ s <;> simp [f, indicator, hi]
  change fiberSum μ f = μ s
  rw [fiberSum_refine hμ f f.val {0, 1} hp id (fun _ => rfl)]
  have hs : {i | f.val i = 1} = s := by
    ext i
    simp [f, indicator]
  simp [hs]

/-- The finite-range functions are generated by indicators. -/
private theorem expand_indicators (f : bounded I) :
    (∑ a ∈ values f, a • indicator {i | f.val i = a}) = f := by
  classical
  apply Subtype.ext
  change (bounded I).subtype (∑ a ∈ values f, a • indicator {i | f.val i = a}) = f.val
  rw [map_sum]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (f.val i)
    ((mem_values f _).mpr ⟨i, rfl⟩)]
  · rw [map_zsmul, Pi.smul_apply]
    simp [indicator]
  · intro a _ ha
    rw [map_zsmul, Pi.smul_apply]
    simp [indicator, Ne.symm ha]

theorem finiteSumHom_unique (hμ : FinitelyAdditive μ) (m : bounded I →+ A)
    (hm : ∀ s, m (indicator s) = μ s) : m = finiteSumHom hμ := by
  apply AddMonoidHom.ext
  intro f
  calc
    m f = m (∑ a ∈ values f, a • indicator {i | f.val i = a}) :=
      congrArg m (expand_indicators f).symm
    _ = finiteSumHom hμ f := by
      rw [map_sum]
      simp_rw [map_zsmul, hm]
      rfl

/-- The indicator values determine the homomorphism uniquely. -/
theorem finitelyAdditive_iff (μ : Set I → A) :
    FinitelyAdditive μ ↔ ∃! m : bounded I →+ A, ∀ s, m (indicator s) = μ s := by
  constructor
  · exact fun hμ => ⟨finiteSumHom hμ, finiteSumHom_indicator hμ, finiteSumHom_unique hμ⟩
  · rintro ⟨m, hm, _⟩
    rw [← show (fun s => m (indicator s)) = μ from funext hm]
    exact indicator_additive m

/-- Additive maps on bounded integer functions correspond to finitely additive
set functions, with no restriction on the cardinalities of the two types. -/
noncomputable def measureEquiv (I : Type u) (A : Type v) [AddCommGroup A] :
    (bounded I →+ A) ≃ {μ : Set I → A // FinitelyAdditive μ} where
  toFun m := ⟨fun s => m (indicator s), indicator_additive m⟩
  invFun μ := finiteSumHom μ.property
  left_inv m := (finiteSumHom_unique (indicator_additive m) m (fun _ => rfl)).symm
  right_inv μ := Subtype.ext (funext (finiteSumHom_indicator μ.property))

end Rychkov

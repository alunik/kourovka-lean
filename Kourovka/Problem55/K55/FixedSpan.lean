import K55.Reduction
import Mathlib

/-! Coordinates of the additive image over the central fixed field. -/
noncomputable section
set_option autoImplicit false
namespace K55
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev W (F : Subfield K) (f : A →+ V) := Submodule.span F (Set.range f)

def projectW (F : Subfield K) (f : A →+ V) : A →+ W F f :=
  f.codRestrict (W F f).toAddSubgroup fun a => Submodule.subset_span (Set.mem_range_self a)

lemma spansW (F : Subfield K) (f : A →+ V) :
    Submodule.span F (Set.range (projectW F f)) = ⊤ := by
  rw [Submodule.span_range_subtype_eq_top_iff]
  rfl

variable {ι : Type} [Fintype ι]
  (b : Basis ι K V) (f : A →+ V) (F : Subfield K)

theorem coord_fixed {σ : RingAut K} (hF : ∀ x : K, x ∈ F ↔ σ x = x)
    (C : V ≃+ V) (hC : ∀ a x, C (a • x) = σ a • C x)
    (c : K) (hc : c ≠ 0) (hf : ∀ a, C (f a) = c • f a) (hb : ∀ i, b i ∈ Set.range f) :
    ∀ i (x : W F f), b.coord i x.val ∈ F := by
  intro i x
  have hx : C x.val = c • x.val := by
    have : x.val ∈ Submodule.span F (Set.range f) := x.property
    generalize x.val = y at this ⊢
    induction this using Submodule.span_induction with
    | mem z hz => obtain ⟨a,rfl⟩ := hz; exact hf a
    | zero => rw [map_zero,smul_zero]
    | add a b _ _ ha hb => rw [map_add,ha,hb,smul_add]
    | smul a y _ hy =>
      change C ((a : K) • y) = c • (a.val • y)
      rw [hC, (hF _).mp a.property, hy, smul_comm]
  have e : C x.val = ∑ j, (c * σ (b.coord j x.val)) • b j := by
    calc
      C x.val = C (∑ j, b.repr x.val j • b j) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨a, ha⟩ := hb j
        rw [hC, ← ha, hf, smul_smul, mul_comm]
        rfl
  rw [hx] at e
  have h := congrArg (b.coord i) e
  classical
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact (hF _).mpr (mul_left_cancel₀ hc h.symm)

variable (h : ∀ i (x : W F f), b.coord i x.val ∈ F)

def coordinates : W F f →ₗ[F] (ι → F) where
  toFun x i := ⟨_, h i x⟩
  map_add' x y := by
    funext i
    exact Subtype.ext (map_add (b.coord i) x.val y.val)
  map_smul' a x := by
    funext i
    exact Subtype.ext (map_smul (b.coord i) a.val x.val)

include b h in
theorem finiteW : FiniteDimensional F (W F f) := by
  apply Module.Finite.of_injective (coordinates b f F h)
  intro x y he
  apply Subtype.ext
  exact b.ext_elem_iff.mpr fun i => congrArg Subtype.val (congrFun he i)

end K55


import K55.FixedSpan

/-! Passing finite generation across the fixed-field reduction. -/
noncomputable section
set_option autoImplicit false
namespace K55
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

lemma clear_small {S : Subring K} [IsFractionRing S K] {f : A →+ V}
    (hf : Small S f) (l : V →ₗ[K] K) :
    ∃ a : K, a ≠ 0 ∧ ∀ x, a * l (f x) ∈ S := by
  obtain ⟨N,⟨s,hs⟩,h⟩ := hf
  obtain ⟨⟨d,hd⟩,he⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S) s l
  refine ⟨d, fun hh => (mem_nonZeroDivisors_iff_ne_zero.mp hd) (Subtype.ext hh), ?_⟩
  intro x
  have hx := h x
  rw [← hs] at hx
  generalize f x = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha⟩ := he y hy
    change (a : K) = (d : K) * l y at ha
    rw [← ha]
    exact a.property
  | zero => rw [map_zero,mul_zero]; exact S.zero_mem
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact S.add_mem hx hy
  | smul c x _ hx =>
    rw [Subring.smul_def,map_smul,smul_eq_mul,mul_left_comm]
    exact S.mul_mem c.property hx

variable {ι : Type} [Fintype ι]
  (b : Basis ι K V) (f : A →+ V) (F : Subfield K)
  (h : ∀ i (x : W F f), b.coord i x.val ∈ F)
  (S : Subring K) [IsFractionRing S K] (R : Subring F) [IsNoetherianRing R]

include h in
theorem fixed_lattice (hf : Small S f)
    (hc : ∀ a : K, a ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∀ x : F, a * (x:K) ∈ S → c * x ∈ R) :
    (Submodule.span R (Set.range (projectW F f))).FG := by
  let T := Submodule.span R (Set.range (projectW F f))
  let L := coordinates b f F h
  have key (i : ι) : ∃ c : F, c ≠ 0 ∧ ∀ x ∈ T, c * L x i ∈ R := by
    obtain ⟨a,ha,hi⟩ := clear_small hf (b.coord i)
    obtain ⟨c,hc0,hh⟩ := hc a ha
    refine ⟨c,hc0,?_⟩
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,rfl⟩ := hy
      exact hh _ (hi z)
    | zero => rw [map_zero,Pi.zero_apply,mul_zero]; exact R.zero_mem
    | add x y _ _ hx hy => rw [map_add,Pi.add_apply,mul_add]; exact R.add_mem hx hy
    | smul r x _ hx =>
      rw [Subring.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
      exact R.mul_mem r.property hx
  choose c hc hm using key
  let g : T →ₗ[R] (ι → R) := {
    toFun x i := ⟨_,hm i x x.property⟩
    map_add' x y := by
      funext i
      apply Subtype.ext
      change c i * L (x.val + y.val) i = c i * L x.val i + c i * L y.val i
      rw [map_add,Pi.add_apply,mul_add]
    map_smul' r x := by
      funext i
      apply Subtype.ext
      change c i * L (r.val • x.val) i = r.val * (c i * L x.val i)
      rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective g
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  apply b.ext_elem_iff.mpr
  intro i
  have he : L x.val i = L y.val i :=
    mul_left_cancel₀ (hc i) (congrArg Subtype.val (congrFun e i))
  exact congrArg Subtype.val he

end K55


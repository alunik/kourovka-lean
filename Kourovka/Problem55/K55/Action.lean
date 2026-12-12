import Mathlib

/-!
An equivariant crossed embedding for a metabelian group.  We take all
automorphic translates of the usual section cocycle simultaneously.
The group algebra span is finite because the crossed rule expresses all
images using the images of a finite generating set.
-/

noncomputable section
open scoped IsMulCommutative

namespace K55

/-- The action on the abelianization. -/
def abAction (M : Type) [Group M] : MulAut M →* MulAut (Abelianization M) where
  toFun e := e.abelianizationCongr
  map_one' := MulEquiv.ext <| by rintro ⟨m⟩; rfl
  map_mul' _ _ := MulEquiv.ext <| by rintro ⟨m⟩; rfl

@[simp] theorem abAction_of {M : Type} [Group M] (e : MulAut M) (m : M) :
    abAction M e (Abelianization.of m) = Abelianization.of (e m) := rfl

namespace Crossed

variable {M : Type} [Group M]

def rep (b : Abelianization M) : M :=
  Function.surjInv (show Function.Surjective (Abelianization.of : M →* Abelianization M)
    from QuotientGroup.mk'_surjective (commutator M)) b

@[simp] theorem of_rep (b : Abelianization M) : Abelianization.of (rep b) = b :=
  Function.surjInv_eq _ b

/-- The section cocycle with values in the derived subgroup. -/
def step (m : M) (b : Abelianization M) : commutator M :=
  ⟨rep b * m * (rep (b * Abelianization.of m))⁻¹, by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    simp⟩

theorem step_mul (m n : M) (b : Abelianization M) :
    step (m * n) b = step m b * step n (b * Abelianization.of m) := by
  apply Subtype.ext
  simp [step, mul_assoc]

abbrev Raw (M : Type) [Group M] :=
  MulAut M → Abelianization M → Additive (Abelianization M) × Additive (commutator M)

variable [IsMulCommutative (commutator M)]

/-- Translation in each automorphic coordinate. -/
def shift (M : Type) [Group M] [IsMulCommutative (commutator M)] :
    Representation ℤ (Abelianization M) (Raw M) where
  toFun x := {
    toFun := fun f a b => f a (b * abAction M a x)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext a b
    change f a (b * abAction M a 1) = f a b
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro f
    funext a b
    change f a (b * abAction M a (x * y)) = f a ((b * abAction M a x) * abAction M a y)
    rw [map_mul, mul_assoc]

abbrev Space (M : Type) [Group M] [IsMulCommutative (commutator M)] := (shift M).asModule
abbrev Ring (M : Type) [Group M] := MonoidAlgebra ℤ (Abelianization M)

def coord (v : Space M) : Raw M := (shift M).asModuleEquiv v

theorem coord_injective : Function.Injective (coord (M := M)) :=
  (shift M).asModuleEquiv.injective

@[simp] theorem coord_add (v w : Space M) :
    coord (v + w) = coord v + coord w := rfl

@[simp] theorem coord_single (v : Space M) (x : Abelianization M) (z : ℤ)
    (a : MulAut M) (b : Abelianization M) :
    coord (MonoidAlgebra.single x z • v) a b = z • coord v a (b * abAction M a x) := by
  unfold coord
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single]
  rfl

def delta (m : M) : Space M :=
  (shift M).asModuleEquiv.symm fun a b =>
    (Additive.ofMul (Abelianization.of (a m)), Additive.ofMul (step (a m) b))

theorem delta_injective : Function.Injective (delta (M := M)) := by
  intro m n h
  have h1 := congrArg (fun v => (coord v (1 : MulAut M) 1).1.toMul) h
  have h2 := congrArg (fun v => ((coord v (1 : MulAut M) 1).2.toMul : M)) h
  change Abelianization.of m = Abelianization.of n at h1
  change rep (1 : Abelianization M) * m * (rep (1 * Abelianization.of m))⁻¹ =
    rep (1 : Abelianization M) * n * (rep (1 * Abelianization.of n))⁻¹ at h2
  rw [h1] at h2
  exact mul_left_cancel (mul_right_cancel h2)

theorem delta_mul (m n : M) :
    delta (m * n) = delta m + MonoidAlgebra.single (Abelianization.of m) (1 : ℤ) • delta n := by
  apply coord_injective
  funext a b
  rw [coord_add, Pi.add_apply, Pi.add_apply, coord_single, one_smul, abAction_of]
  change (Additive.ofMul (Abelianization.of (a (m * n))), Additive.ofMul (step (a (m * n)) b)) =
    (Additive.ofMul (Abelianization.of (a m) * Abelianization.of (a n)),
      Additive.ofMul (step (a m) b * step (a n) (b * Abelianization.of (a m))))
  rw [map_mul, map_mul, step_mul]

theorem delta_one : delta (1 : M) = 0 := by
  have h := delta_mul (1 : M) 1
  rw [one_mul, map_one, ← MonoidAlgebra.one_def, one_smul] at h
  exact (add_left_cancel (show delta (1 : M) + delta (1 : M) = delta 1 + 0 by
    rw [add_zero, ← h]))


/-- Change the automorphism coordinate by right translation. -/
def changeIndex (e : MulAut M) : Space M →+ Space M where
  toFun v := (shift M).asModuleEquiv.symm fun a => coord v (a * e)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coord_changeIndex (e : MulAut M) (v : Space M) (a : MulAut M)
    (b : Abelianization M) :
    coord (changeIndex e v) a b = coord v (a * e) b := rfl

theorem changeIndex_smul (e : MulAut M) (r : Ring M) (v : Space M) :
    changeIndex e (r • v) = MonoidAlgebra.domCongr ℤ ℤ (abAction M e) r • changeIndex e v := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_smul, map_add, map_add, add_smul, hx, hy]
  | single x z =>
    apply coord_injective
    funext a b
    rw [MonoidAlgebra.domCongr_single, coord_changeIndex, coord_single, coord_single,
      coord_changeIndex, map_mul, MulAut.mul_apply]

@[simp] theorem changeIndex_delta (e : MulAut M) (m : M) :
    changeIndex e (delta m) = delta (e m) := rfl

@[simp] theorem changeIndex_one (v : Space M) : changeIndex 1 v = v := by
  apply coord_injective
  funext a b
  rw [coord_changeIndex, mul_one]

theorem changeIndex_mul (e f : MulAut M) (v : Space M) :
    changeIndex (e * f) v = changeIndex e (changeIndex f v) := by
  apply coord_injective
  funext a b
  rw [coord_changeIndex, coord_changeIndex, coord_changeIndex, mul_assoc]

def D (M : Type) [Group M] [IsMulCommutative (commutator M)] : Submodule (Ring M) (Space M) :=
  Submodule.span (Ring M) (Set.range delta)

theorem delta_mem (m : M) : delta m ∈ D M :=
  Submodule.subset_span (Set.mem_range_self m)

theorem changeIndex_mem (e : MulAut M) {v : Space M} (hv : v ∈ D M) :
    changeIndex e v ∈ D M := by
  unfold D at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨m, rfl⟩ := hv
    exact delta_mem (e m)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r v _ hv => rw [changeIndex_smul]; exact Submodule.smul_mem _ _ hv

theorem finite_D [Group.FG M] : Module.Finite (Ring M) (D M) := by
  obtain ⟨s, hs, hs'⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp
    (inferInstance : Group.FG M))
  let U := Submodule.span (Ring M) (delta '' s)
  have heq : D M = U := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨m, rfl⟩
      have hm : m ∈ Submonoid.closure s := hs.symm ▸ Submonoid.mem_top m
      change delta m ∈ U
      induction hm using Submonoid.closure_induction with
      | mem m hm => exact Submodule.subset_span ⟨m, hm, rfl⟩
      | one => rw [delta_one]; exact U.zero_mem
      | mul a b _ _ ha hb => rw [delta_mul]; exact U.add_mem ha (U.smul_mem _ hb)
    · rintro _ ⟨m, _, rfl⟩
      exact delta_mem m
  exact Module.Finite.iff_fg.mpr (heq.symm ▸ Submodule.fg_span (hs'.image delta))

def actionAdd (e : MulAut M) : (D M) ≃+ (D M) where
  toFun v := ⟨changeIndex e v.val, changeIndex_mem e v.property⟩
  invFun v := ⟨changeIndex e⁻¹ v.val, changeIndex_mem e⁻¹ v.property⟩
  left_inv v := Subtype.ext <| by
    change changeIndex e⁻¹ (changeIndex e v.val) = v.val
    rw [← changeIndex_mul, inv_mul_cancel, changeIndex_one]
  right_inv v := Subtype.ext <| by
    change changeIndex e (changeIndex e⁻¹ v.val) = v.val
    rw [← changeIndex_mul, mul_inv_cancel, changeIndex_one]
  map_add' x y := Subtype.ext (map_add (changeIndex e) x.val y.val)

def action (M : Type) [Group M] [IsMulCommutative (commutator M)] :
    MulAut M →* (D M ≃ₗ[ℤ] D M) where
  toFun e := (actionAdd e).toIntLinearEquiv
  map_one' := LinearEquiv.ext fun v => Subtype.ext (changeIndex_one v.val)
  map_mul' e f := LinearEquiv.ext fun v => Subtype.ext (changeIndex_mul e f v.val)

theorem action_injective : Function.Injective (action M) := by
  intro e f h
  apply MulEquiv.ext
  intro m
  have h' := DFunLike.congr_fun h (⟨delta m, delta_mem m⟩ : D M)
  exact delta_injective (congrArg Subtype.val h')

theorem action_smul (e : MulAut M) (r : Ring M) (v : D M) :
    action M e (r • v) = MonoidAlgebra.domCongr ℤ ℤ (abAction M e) r • action M e v :=
  Subtype.ext (changeIndex_smul e r v.val)

end Crossed

/-- A faithful action, semilinear over the natural action on the group algebra
of the abelianization, on a module finite over that algebra. -/
theorem exists_semilinear_action (M : Type) [Group M] [Group.FG M]
    [IsMulCommutative (commutator M)] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (MonoidAlgebra ℤ (Abelianization M)) V)
      (_ : Module.Finite (MonoidAlgebra ℤ (Abelianization M)) V)
      (ρ : MulAut M →* (V ≃ₗ[ℤ] V)),
      Function.Injective ρ ∧ ∀ e r v, ρ e (r • v) =
        MonoidAlgebra.domCongr ℤ ℤ (abAction M e) r • ρ e v :=
  ⟨Crossed.D M, inferInstance, inferInstance, Crossed.finite_D, Crossed.action M,
    Crossed.action_injective, Crossed.action_smul⟩

end K55


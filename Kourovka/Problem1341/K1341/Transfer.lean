import K1341.FreeTree
import K1341.TreeDefs
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Tree actions on subgroups of ultrapowers

We transfer the metric axioms using representatives. For a geodesic parameter
the two bounds need only hold on a large set, so off that set we can choose
the initial endpoint. For medians the witnesses exist at every index.
-/

namespace K1341

open Filter

variable {ι X Λ : Type} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-- Taking an ultrapower preserves the tree metric, with the distance group
replaced by its ordered ultrapower. -/
theorem TreeMetric.ultrapower {d : X → X → Λ} (hd : TreeMetric d)
    (u : Ultrafilter ι) :
    TreeMetric (Germ.map₂ (l := u.toFilter) d) where
  nonneg x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y => exact Eventually.of_forall fun i => hd.nonneg (x i) (y i)
  eq_zero x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      change (Germ.ofFun (l := u.toFilter) (fun i => d (x i) (y i)) =
        Germ.ofFun (fun _ => 0)) ↔ _
      rw [Germ.coe_eq, Germ.coe_eq]
      exact ⟨fun h => h.mono fun i hi => (hd.eq_zero (x i) (y i)).mp hi,
        fun h => h.mono fun i hi => (hd.eq_zero (x i) (y i)).mpr hi⟩
  symm x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      exact Germ.coe_eq.mpr (Eventually.of_forall fun i => hd.symm (x i) (y i))
  triangle x y z := by
    induction x, y, z using Germ.inductionOn₃ with
    | _ x y z => exact Eventually.of_forall fun i => hd.triangle (x i) (y i) (z i)
  geodesic x y t := by
    classical
    induction x, y, t using Germ.inductionOn₃ with
    | _ x y t =>
      intro h₁ h₂
      have h : ∀ᶠ i in u.toFilter, 0 ≤ t i ∧ t i ≤ d (x i) (y i) :=
        Eventually.and h₁ h₂
      have aux (i : ι) : ∃ p, 0 ≤ t i ∧ t i ≤ d (x i) (y i) →
          d (x i) p = t i ∧ d (x i) p + d p (y i) = d (x i) (y i) := by
        by_cases hi : 0 ≤ t i ∧ t i ≤ d (x i) (y i)
        · obtain ⟨p,hp⟩ := hd.geodesic (x i) (y i) (t i) hi.1 hi.2
          exact ⟨p, fun _ => hp⟩
        · exact ⟨x i, fun h' => False.elim (hi h')⟩
      obtain ⟨p,hp⟩ := Classical.axiomOfChoice aux
      exact ⟨Germ.ofFun p, Germ.coe_eq.mpr (h.mono fun i hi => (hp i hi).1),
        Germ.coe_eq.mpr (h.mono fun i hi => (hp i hi).2)⟩
  median x y z := by
    induction x, y, z using Germ.inductionOn₃ with
    | _ x y z =>
      obtain ⟨p,hp⟩ := Classical.axiomOfChoice fun i => hd.median (x i) (y i) (z i)
      exact ⟨Germ.ofFun p, Germ.coe_eq.mpr (Eventually.of_forall fun i => (hp i).1),
        Germ.coe_eq.mpr (Eventually.of_forall fun i => (hp i).2.1),
        Germ.coe_eq.mpr (Eventually.of_forall fun i => (hp i).2.2)⟩
  four_point x y z w := by
    induction x, y, z using Germ.inductionOn₃ with
    | _ x y z =>
      induction w using Germ.inductionOn with
      | _ w =>
        rw [Germ.max_def]
        exact Eventually.of_forall fun i => hd.four_point (x i) (y i) (z i) (w i)

section Actions

variable {G : Type} [Group G]

/-- A left-invariant tree metric gives all subgroups a free action by left
multiplication. The square condition excludes point-exchanging elements. -/
theorem treeFree_of_leftInvariant (H : Subgroup G) {d : G → G → Λ}
    (hd : TreeMetric d) (hleft : ∀ g x y, d (g * x) (g * y) = d x y)
    (hsq : ∀ g : G, g * g = 1 → g = 1) : TreeFree H := by
  let : MulAction H G := {
    smul := fun g x => (g : G) * x
    one_smul := fun x => one_mul x
    mul_smul := fun g h x => mul_assoc (g : G) (h : G) x }
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, G, ⟨1⟩, d, inferInstance,
    hd, fun g => hleft g, ?_, ?_⟩
  · intro g x hx
    exact Subtype.ext (mul_right_cancel (hx.trans (one_mul x).symm))
  · intro g x y hxy hyx
    change (g : G) * x = y at hxy
    change (g : G) * y = x at hyx
    have hg : (g : G) = 1 := hsq g <| mul_right_cancel (b := x) <| by
      rw [mul_assoc, hxy, hyx, one_mul]
    rw [hg, one_mul] at hxy
    exact hxy

/-- The action on the ultrapower of the tree, restricted to an arbitrary
subgroup. This uses only one consequence of unique roots. -/
theorem ultraTreeFree_of_metric [HasUniqueRoots G] (u : Ultrafilter ι)
    (H : Subgroup (Germ u.toFilter G)) {d : G → G → Λ}
    (hd : TreeMetric d) (hleft : ∀ g x y, d (g * x) (g * y) = d x y) :
    TreeFree H := by
  apply treeFree_of_leftInvariant H (hd.ultrapower u)
  · intro g x y
    induction g, x, y using Germ.inductionOn₃ with
    | _ g x y =>
      exact Germ.coe_eq.mpr (Eventually.of_forall fun i => hleft (g i) (x i) (y i))
  · intro g
    induction g using Germ.inductionOn with
    | _ g =>
      intro h
      have h' : ∀ᶠ i in u.toFilter, g i * g i = 1 := Germ.coe_eq.mp h
      exact Germ.coe_eq.mpr <| h'.mono fun i hi => by
        apply HasUniqueRoots.pow_left_injective (show (2 : ℕ) ≠ 0 by decide)
        change g i ^ 2 = (1 : G) ^ 2
        rw [pow_two, hi, one_pow]
end Actions

/-- Every subgroup of the chosen ultrapower of a free group admits a free
isometric action without inversions on a Λ-tree. -/
theorem ultraTreeFree {α : Type} [DecidableEq α]
    (H : Subgroup (Germ (Filter.hyperfilter ℕ).toFilter (FreeGroup α))) :
    TreeFree H := by
  obtain ⟨_, hd, hleft⟩ := freeTreeMetric (α := α)
  exact ultraTreeFree_of_metric (Filter.hyperfilter ℕ) H hd hleft

end K1341

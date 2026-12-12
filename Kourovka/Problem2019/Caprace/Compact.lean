import Caprace.Schreier
import Caprace.Endpoint
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Perm

/-! Compactness of the choices. This lets the counting argument use finite
length cutoffs, with a fixed sheet number throughout. -/
set_option autoImplicit false
open Filter
namespace Caprace
namespace Schreier.Data

variable {n : ℕ} {ι : Type*}

theorem constantOnFilter {α : Type*} [Finite α] (f : ι → α) (U : Ultrafilter ι) :
    ∃ a, ∀ᶠ i in U, f i = a := by
  apply (Ultrafilter.eventually_exists_iff (f := U) (P := fun a i => f i = a)).mp
  exact Filter.Eventually.of_forall fun i => ⟨f i, rfl⟩

theorem perm_limit (D : ι → Data n) (U : Ultrafilter ι) :
    ∃ L : Data n, ∀ s t (y : Letter n t), ∀ᶠ i in U, (D i).perm s y = L.perm s y := by
  classical
  have h := fun s t (y : Letter n t) => constantOnFilter (fun i => (D i).perm s y) U
  choose p hp using h
  refine ⟨⟨fun s {_} y => p s _ y, ?_⟩, hp⟩
  intro s t y hne
  obtain ⟨i, hi⟩ := (hp s t y).exists
  rw [← hi]
  exact (D i).fix s y hne

theorem expansion_limit (D : ι → Data n) (U : Ultrafilter ι) :
    ∃ L : Data n, ∀ w, ∀ᶠ i in U, (D i).expand w = L.expand w := by
  obtain ⟨L, hp⟩ := perm_limit D U
  have hy : ∀ (t : Bool) (y : Letter n t), ∀ᶠ i in U, (D i).image y = L.image y := by
    intro t y
    induction y with
    | root t => exact Filter.Eventually.of_forall (fun _ => rfl)
    | @child s t y j ok ih =>
      filter_upwards [ih, hp s t y] with i hi he
      simp only [image, hi, he]
  refine ⟨L, fun w => ?_⟩
  induction w using FreeGroup.induction_on with
  | one => simp
  | of g =>
    simp only [expand, FreeGroup.lift_apply_of]
    rcases g with _ | ⟨t, y⟩
    · exact Filter.Eventually.of_forall (fun _ => rfl)
    · exact hy t y
  | inv_of g ih =>
    filter_upwards [ih] with i hi
    rw [map_inv, map_inv, hi]
  | mul x y hx hy =>
    filter_upwards [hx, hy] with i hi hj
    rw [map_mul, map_mul, hi, hj]

def biasUpTo (L : Data n) (R : ℕ) : Prop :=
  ∀ g ∈ L.K, g ≠ 1 → g.toWord.length ≤ R →
    (g.toWord.map Prod.fst).count false < (g.toWord.map Prod.fst).count true

theorem of_finite_radii (h : ∀ R : ℕ, ∃ D : Data n, biasUpTo D R) :
    ∃ D : Data n, LetterBias D.K := by
  choose D hD using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨L, hL⟩ := expansion_limit D U
  refine ⟨L, ?_⟩
  rintro g ⟨w, rfl⟩ he
  have hr : ∀ᶠ i in U, (L.expand w).toWord.length ≤ i :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i, hi, hj⟩ := ((hL w).and hr).exists
  exact hD i _ ⟨w, hi⟩ he hj

end Schreier.Data

theorem kourovka_20_19_of_finite_radii {n : ℕ}
    (h : ∀ R : ℕ, ∃ D : Schreier.Data n, D.biasUpTo R) :
    ∃ A B : Subgroup (FreeGroup Bool), Infinite A ∧ Infinite B ∧
      Commensurated A ∧ Commensurated B ∧ A ⊓ B = ⊥ := by
  obtain ⟨D, hb⟩ := Schreier.Data.of_finite_radii h
  exact pair_of_bias D.K (commensurated_of_generators _ D.of_mem_commensurator)
    (infinitely_many_b _ D.b_mem) hb

end Caprace
#print axioms Caprace.kourovka_20_19_of_finite_radii

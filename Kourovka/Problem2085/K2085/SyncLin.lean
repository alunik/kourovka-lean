import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Finset
namespace K2085.Sync
variable {E I : Type} [Fintype E]

def dot (f u : E → ℤ) := ∑ e, f e * u e

theorem vary (f u : E → ℤ) (e : E) (t : ℤ) [DecidableEq E] :
    dot f (fun x => u x + if x = e then t else 0) = dot f u + f e * t := by
  simp [dot, mul_add, Finset.sum_add_distrib, mul_ite]

theorem generic (L : I → E → ℤ) (hL : ∀ a, ∃ e, L a e ≠ 0) (s : Finset I) :
    ∃ u : E → ℤ, ∀ a ∈ s, dot (L a) u ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨e,he⟩ := hL a
    obtain ⟨t,ht⟩ := ((insert a s).image fun b => (-dot (L b) u) / L b e).exists_notMem
    refine ⟨fun x => u x + if x = e then t else 0, fun b hb => ?_⟩
    rw [vary]
    intro h
    by_cases hzero : L b e = 0
    · rcases mem_insert.mp hb with rfl|hb
      · exact he hzero
      · exact hu b hb (by simpa [hzero] using h)
    · apply ht
      refine mem_image.mpr ⟨b,hb,?_⟩
      have heq : -dot (L b) u = L b e * t := by omega
      rw [heq, Int.mul_ediv_cancel_left _ hzero]

variable [Fintype I]
theorem directions (L : I → E → ℤ) (hL : ∀ a, ∃ e, L a e ≠ 0)
    (hsep : ∀ a b, a ≠ b → ∃ e, L a e ≠ 0 ∧ L b e = 0) :
    ∃ u v : E → ℤ, (∀ a, dot (L a) u ≠ 0) ∧ ∀ a b, a ≠ b →
      dot (L a) u * dot (L b) v - dot (L b) u * dot (L a) v ≠ 0 := by
  classical
  obtain ⟨u,hu⟩ := generic L hL univ
  let J := {ab : I × I // ab.1 ≠ ab.2}
  let G : J → E → ℤ := fun j e =>
    dot (L j.val.1) u * L j.val.2 e - dot (L j.val.2) u * L j.val.1 e
  have hG : ∀ j, ∃ e, G j e ≠ 0 := by
    intro j
    obtain ⟨e,he,hf⟩ := hsep _ _ j.property
    refine ⟨e,?_⟩
    simp [G, hf, he, hu _ (mem_univ _)]
  obtain ⟨v,hv⟩ := generic G hG univ
  refine ⟨u,v,fun a => hu a (mem_univ _),fun a b hab => ?_⟩
  have h := hv ⟨(a,b),hab⟩ (mem_univ _)
  change (∑ e, (dot (L a) u * L b e - dot (L b) u * L a e) * v e) ≠ 0 at h
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at h
  exact h

theorem grow (A C : I → ℤ) (ha : ∀ i, A i ≠ 0) (R : ℤ) (hR : 0 ≤ R) :
    ∃ T : ℤ, ∀ i, R < |T * A i + C i| := by
  let T := R + (∑ j, |C j|) + 1
  have h0 : 0 ≤ T := by unfold T; positivity
  refine ⟨T, fun i => ?_⟩
  have h₁ : |C i| ≤ ∑ j, |C j| :=
    single_le_sum (fun j _ => abs_nonneg (C j)) (mem_univ i)
  have h₂ : 1 ≤ |A i| := by have := abs_pos.mpr (ha i); omega
  have h₃ : T ≤ |T * A i| := by
    rw [abs_mul, abs_of_nonneg h0]
    exact le_mul_of_one_le_right h0 h₂
  have h₄ := abs_sub (T * A i + C i) (C i)
  rw [add_sub_cancel_right] at h₄
  dsimp [T] at *
  omega

end K2085.Sync

namespace K2085.Sync
variable {I : Type} [Fintype I] [DecidableEq I]

def dets (A C : I → ℤ) (i : I) : ℤ :=
  ∏ j ∈ univ.erase i, (A i * C j - A j * C i)

theorem distribute (A C : I → ℤ) (T : ℤ) (r : I → ℤ) :
    ∃ t : ℤ, ∀ i, t ≡ (∏ j, dets A C j) * r i [ZMOD T * A i + C i] := by
  let s := fun i => T * A i + C i
  let f := fun i => (∏ j ∈ univ.erase i, A i * s j) *
    (∏ j ∈ univ.erase i, dets A C j) * r i
  refine ⟨∑ i, f i, fun i => ?_⟩
  have h : (∑ j, f j) ≡ f i [ZMOD s i] := by
    apply Int.sum_modEq_single (by simp)
    intro j _ hji
    apply Dvd.dvd.modEq_zero_int
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    refine dvd_trans (dvd_mul_left (s i) (A j)) ?_
    exact Finset.dvd_prod_of_mem (fun k => A j * s k) (mem_erase.mpr ⟨hji.symm,mem_univ i⟩)
  apply h.trans
  rw [← Finset.mul_prod_erase univ (dets A C) (mem_univ i)]
  apply Int.ModEq.mul _ (Int.ModEq.refl _)
  apply Int.ModEq.mul _ (Int.ModEq.refl _)
  apply Int.ModEq.prod
  intro j _
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-A j, ?_⟩
  dsimp [s]
  ring

theorem arrange (A C : I → ℤ) (ha : ∀ i, A i ≠ 0)
    (hd : ∀ i j, i ≠ j → A i * C j - A j * C i ≠ 0) (N : ℕ) :
    ∃ T D : ℤ, 0 < D ∧ (∀ i, (D+1)*(2*(N:ℤ)+1) < |T*A i+C i|) ∧
      ∀ r : I → ℤ, ∃ t : ℤ, ∀ i, t ≡ D * r i [ZMOD T * A i+C i] := by
  let d := ∏ j, dets A C j
  have hd0 : d ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
    exact hd i j (mem_erase.mp hj).1.symm
  obtain ⟨T,hT⟩ := grow A C ha ((|d|+1)*(2*(N:ℤ)+1)) (by positivity)
  refine ⟨T,|d|,abs_pos.mpr hd0,hT,fun r => ?_⟩
  obtain ⟨b,hb⟩ : d ∣ |d| := by simp
  rw [hb]
  simpa only [mul_assoc] using distribute A C T (fun i => b * r i)

end K2085.Sync

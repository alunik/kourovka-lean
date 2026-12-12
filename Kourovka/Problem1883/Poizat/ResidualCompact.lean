import Poizat.Basic
import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
import Mathlib.Algebra.Group.Pointwise.Set.Finite

open Set Filter
open scoped Pointwise

namespace Poizat.Residual

variable {G : Type*} [Group G]

/-- In each quotient the same element represents the limit along the hyperfilter. -/
def HasLimit (N : ℕ → FiniteIndexNormalSubgroup G) (f : ℕ → G) : Prop :=
  ∃ x : G, ∀ k : ℕ, ∀ᶠ i in (hyperfilter ℕ).toFilter,
    QuotientGroup.mk' (N k).toSubgroup (f i) =
      QuotientGroup.mk' (N k).toSubgroup x

variable {N : ℕ → FiniteIndexNormalSubgroup G}

/-- An ultrafilter on a set with only finitely many exceptions to each
congruence either concentrates at one point or tends to the identity. -/
theorem limit_of_finite_exceptions {S : Set G}
    (hS : ∀ k, (S \ (N k : Set G)).Finite)
    (f : ℕ → G) (hf : ∀ i, f i ∈ S) : HasLimit N f := by
  let p := Ultrafilter.map f (hyperfilter ℕ)
  by_cases h : ∃ x, p = pure x
  · obtain ⟨x, hx⟩ := h
    refine ⟨x, fun k => ?_⟩
    let A := {y | QuotientGroup.mk' (N k).toSubgroup y =
      QuotientGroup.mk' (N k).toSubgroup x}
    have ha : A ∈ p := by rw [hx]; exact Ultrafilter.mem_pure.mpr rfl
    exact Ultrafilter.mem_map.mp ha
  · refine ⟨1, fun k => ?_⟩
    have hc : (S \ (N k : Set G))ᶜ ∈ p := by
      refine Ultrafilter.compl_mem_iff_notMem.mpr fun hm => ?_
      obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem (hS k) hm
      exact h ⟨x, hx⟩
    have hv : ∀ᶠ i in (hyperfilter ℕ).toFilter, f i ∉ S \ (N k : Set G) :=
      Ultrafilter.mem_map.mp hc
    refine hv.mono fun i hi => ?_
    rw [map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact of_not_not fun hnot => hi ⟨hf i, hnot⟩

theorem limit_of_pow {S : Set G} (hS : ∀ k, (S \ (N k : Set G)).Finite)
    (n : ℕ) (f : ℕ → G) (hf : ∀ i, f i ∈ S ^ n) : HasLimit N f := by
  induction n generalizing f with
  | zero =>
    refine ⟨1, fun k => Eventually.of_forall fun i => ?_⟩
    rw [show f i = 1 by simpa using hf i]
  | succ n ih =>
    simp only [pow_succ, Set.mem_mul] at hf
    choose a ha b hb heq using hf
    obtain ⟨x, hx⟩ := ih a ha
    obtain ⟨y, hy⟩ := limit_of_finite_exceptions hS b hb
    refine ⟨x * y, fun k => ((hx k).and (hy k)).mono fun i hi => ?_⟩
    rw [← heq i, map_mul, map_mul, hi.1, hi.2]

/-- A strict chain produces a coherent choice of cosets that no element
represents. At each stage remove the next candidate in the enumeration. -/
theorem exists_no_limit [Countable G] (hN : StrictAnti N) :
    ∃ f : ℕ → G, ¬ HasLimit N f := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  have hstep (i : ℕ) (x : G) : ∃ y : G, x⁻¹ * y ∈ N i ∧
      QuotientGroup.mk' (N (i + 1)).toSubgroup y ≠
        QuotientGroup.mk' (N (i + 1)).toSubgroup (g i) := by
    let q := QuotientGroup.mk' (N (i + 1)).toSubgroup
    by_cases he : q x = q (g i)
    · obtain ⟨t, ht, ht'⟩ := IsConcreteLE.exists_of_lt (hN (Nat.lt_succ_self i))
      refine ⟨x * t, by simpa using ht, ?_⟩
      change q (x * t) ≠ q (g i)
      rw [← he, map_mul]
      intro heq
      have h1 : q t = 1 := mul_left_cancel (heq.trans (mul_one _).symm)
      exact ht' ((QuotientGroup.eq_one_iff t).mp h1)
    · exact ⟨x, by simp, he⟩
  choose step hstay hmiss using hstep
  let f : ℕ → G := Nat.rec 1 step
  have hf (i : ℕ) : f (i + 1) = step i (f i) := rfl
  have hstable (k i : ℕ) (hi : k ≤ i) :
      QuotientGroup.mk' (N k).toSubgroup (f i) =
        QuotientGroup.mk' (N k).toSubgroup (f k) := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      refine Eq.trans ?_ ih
      symm
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, hf i]
      exact hN.antitone hi (hstay i (f i))
  refine ⟨f, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨m, rfl⟩ := hg x
  have hge := (eventually_ge_atTop (m + 1)).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨i, hi, heq⟩ := (hge.and (hx (m + 1))).exists
  exact hmiss m (f m) ((hstable (m + 1) i hi).symm.trans heq)

end Poizat.Residual

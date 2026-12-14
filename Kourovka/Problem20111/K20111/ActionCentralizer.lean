import K20111.Statement
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

noncomputable section
namespace K20111

universe u

/-- In a matrix algebra of finite dimension, the centralizer of a family is
    the centralizer of a finite subfamily. A group violating this cannot be linear. -/
theorem nonlinear_of_tests {A : Type} [Group A] (T : ℕ → A)
    (test : ∀ s : Finset ℕ, ∃ (a : A) (n : ℕ),
      (∀ i ∈ s, T i * a = a * T i) ∧ T n * a ≠ a * T n) :
    Nonlinear.{u} A := by
  classical
  intro F _ m ρ hinj
  let M := Matrix (Fin m) (Fin m) F
  let p : A → M := fun a => (ρ a).val
  have hp (a b : A) : p (a*b) = p a * p b := by
    unfold p
    rw [map_mul]
    rfl
  let W : Finset ℕ → Submodule F M := fun s =>
    (Subalgebra.centralizer F ((p ∘ T) '' (s : Set ℕ))).toSubmodule
  have mem (s : Finset ℕ) (B : M) : B ∈ W s ↔ ∀ i ∈ s, p (T i)*B = B*p (T i) := by
    simp only [W, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
      Set.forall_mem_image, Finset.mem_coe, Function.comp_apply]
  let D : ℕ → Prop := fun d => ∃ s, Module.finrank F (W s) = d
  have hex : ∃ d, D d := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  obtain ⟨a,n,ha,hn⟩ := test s
  have hlt : W (insert n s) < W s := by
    refine lt_of_le_not_ge ?_ ?_
    · intro B hB
      exact (mem s B).mpr fun i hi => (mem _ B).mp hB i (Finset.mem_insert_of_mem hi)
    · intro hle
      have ha' : p a ∈ W s := (mem _ _).mpr fun i hi => by
        rw [← hp, ← hp, ha i hi]
      have h := (mem _ _).mp (hle ha') n (Finset.mem_insert_self _ _)
      rw [← hp, ← hp] at h
      exact hn (hinj (Units.ext h))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hs] at hdim
  exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨insert n s, rfl⟩)) hdim

end K20111

import K1352.Base
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Lemmas

namespace K1352

/-- The two decompositions of a pair and of a triple give the first
two laws. The diagonal test uses a sequence on an initial interval. -/
theorem test_law {Y : Type} (s : Y → Y → Y) (d : ℕ) (hd : 0 < d)
    (h : ∀ a : ℕ → Y, ∃ f : Finset ℕ → Y, (∀ n, f {n} = a n) ∧
      (∀ A B : Finset ℕ, A.Nonempty → B.Nonempty → Disjoint A B →
        f (A ∪ B) = s (f A) (f B)) ∧
      ((∀ i < d+1, a i = a 0) → f (Finset.range (d+2)) = a (d+1))) :
    Law s d := by
  constructor
  · intro x y
    let a : ℕ → Y := fun i => if i = 0 then x else y
    obtain ⟨f,hf,hs,_⟩ := h a
    have h01 : Disjoint ({0} : Finset ℕ) {1} := by simp
    have e := hs {0} {1} (by simp) (by simp) h01
    rw [Finset.union_comm, hs {1} {0} (by simp) (by simp) h01.symm,
        hf, hf] at e
    exact e.symm
  · intro x y z
    let a : ℕ → Y := fun i => if i = 0 then x else if i = 1 then y else z
    obtain ⟨f,hf,hs,_⟩ := h a
    have e := congrArg f (Finset.union_assoc ({0} : Finset ℕ) {1} {2})
    rw [hs ({0} ∪ {1}) {2} (by simp) (by simp) (by simp),
        hs {0} ({1} ∪ {2}) (by simp) (by simp) (by simp),
        hs {0} {1} (by simp) (by simp) (by simp),
        hs {1} {2} (by simp) (by simp) (by simp), hf, hf, hf] at e
    exact e
  · intro x y
    let a : ℕ → Y := fun i => if i < d+1 then x else y
    obtain ⟨f,hf,hs,ht⟩ := h a
    have step (n : ℕ) (hn : 0 < n) :
        f (Finset.range (n+1)) = s (f (Finset.range n)) (a n) := by
      rw [Finset.range_add_one, ← Finset.union_singleton,
          hs _ _ ⟨0,Finset.mem_range.mpr hn⟩ (by simp) (by simp), hf]
    have same (i : ℕ) (hi : i < d+1) : a i = x := ite_eq_left hi
    have rep : ∀ k ≤ d, f (Finset.range (k+1)) = pow1 s x k := by
      intro k hk
      induction k with
      | zero =>
        rw [Finset.range_one, hf]
        exact same 0 (by omega)
      | succ k ih =>
        rw [step (k+1) (by omega), ih (by omega), same (k+1) (by omega), pow1]
    have e := ht (fun i hi => (same i hi).trans (same 0 (by omega)).symm)
    rw [step (d+1) (by omega), rep d le_rfl, show a (d+1) = y from ite_eq_right (by omega)] at e
    exact e

end K1352

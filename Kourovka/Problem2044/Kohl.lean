import Kohl.Count
import Kohl.Escape
import Kohl.Protect
import Kohl.Encode

/-!
# A negative answer to S. Kohl's Kourovka Notebook problem 20.44

The subgroup is the closure (in the algebraic sense) of a finite set of class
transpositions. The injection into the orbit space is given by the points f i.
For every positive multiplier m, every sufficiently large window [-n,n] meets at most
n/m orbits. The bound is stated for every finite partial transversal.
-/
namespace Kohl
open Tag

theorem kourovka_20_44 :
    ∃ s : Set (Equiv.Perm ℤ), s.Finite ∧ (∀ g ∈ s, IsCT g) ∧
      (∃ f : ℕ → ℤ, ∀ i j : ℕ, Related s (f i) (f j) → i = j) ∧
      ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ T : Finset ℤ,
        (∀ x ∈ T, x.natAbs ≤ n) →
        (∀ x ∈ T, ∀ y ∈ T, Related s x y → x = y) →
        m * T.card ≤ n := by
  obtain ⟨s, π, hs, hct, hsur, hp, hr⟩ := encode
  refine ⟨s, hs, hct, ?_, sparse s π hp hr escape⟩
  choose f hf using (fun i : ℕ => hsur (A false, (5:ℤ)^(2*i+1)))
  refine ⟨f, ?_⟩
  intro i j h
  have hconn := (hr _ _).mp h
  rw [hf, hf] at hconn
  exact separate i j hconn

#print axioms kourovka_20_44
#check kourovka_20_44

end Kohl

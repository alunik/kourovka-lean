import Dual.Atomic
import Dual.Diagonal
import Dual.Independent

/-!
Kourovka Notebook 21.13, G. M. Bergman.
A part whose restriction is outside the span splits into another such
part and a disjoint active part. Iterating gives the forbidden family.
-/

noncomputable section
open Set
namespace MaxDual

private theorem split_off (h : DualHom) (A : Set ℕ)
    (bad : res h A ∉ Submodule.span ℤ (Set.range ev)) :
    ∃ B : Set ℕ, B ⊆ A ∧ res h B ∉ Submodule.span ℤ (Set.range ev) ∧
      res h (A \ B) ≠ 0 := by
  have hn : res h A ≠ 0 := by
    intro e
    apply bad
    rw [e]
    exact zero_mem _
  have split : ¬ ∀ S, res (res h A) S = 0 ∨ res (res h A) Sᶜ = 0 :=
    fun a => bad (atomic _ hn a)
  obtain ⟨S, hs⟩ := not_forall.mp split
  rw [res_res, res_res, not_or] at hs
  by_cases key : res h (A ∩ S) ∈ Submodule.span ℤ (Set.range ev)
  · refine ⟨A ∩ Sᶜ, inter_subset_left, ?_, ?_⟩
    · intro hc
      apply bad
      have e := res_compl_add (res h A) S
      rw [res_res, res_res] at e
      rw [← e]
      exact Submodule.add_mem _ key hc
    · rw [show A \ (A ∩ Sᶜ) = A ∩ S by ext i; simp]
      exact hs.1
  · refine ⟨A ∩ S, inter_subset_left, key, ?_⟩
    rw [show A \ (A ∩ S) = A ∩ Sᶜ by ext i; simp]
    exact hs.2

theorem spanning : ⊤ ≤ Submodule.span ℤ (Set.range ev) := by
  intro h _
  by_contra out
  let Bad := {A : Set ℕ // res h A ∉ Submodule.span ℤ (Set.range ev)}
  have nextPart (A : Bad) : ∃ B : Bad, B.val ⊆ A.val ∧ res h (A.val \ B.val) ≠ 0 := by
    obtain ⟨B, sub, hb, active⟩ := split_off h A.val A.property
    exact ⟨⟨B, hb⟩, sub, active⟩
  choose step smaller active using nextPart
  let start : Bad := ⟨univ, by rwa [res_univ]⟩
  let chain : ℕ → Bad := Nat.rec (motive := fun _ => Bad) start (fun _ => step)
  let A : ℕ → Set ℕ := fun n => (chain n).val
  have anti : Antitone A := antitone_nat_of_succ_le (fun n => smaller (chain n))
  let piece (n : ℕ) := A n \ A (n+1)
  have apart {i j : ℕ} (lt : i < j) : Disjoint (piece i) (piece j) :=
    disjoint_left.mpr fun _ hi hj => hi.2 (anti (Nat.succ_le_of_lt lt) hj.1)
  apply no_disjoint h piece
  · intro i j ne
    rcases ne.lt_or_gt with lt|gt
    · exact apart lt
    · exact (apart gt).symm
  · intro n
    have hn : res h (piece n) ≠ 0 := active (chain n)
    obtain ⟨f, hf⟩ : ∃ f : G, res h (piece n) f ≠ 0 := by
      by_contra! hall
      exact hn (AddMonoidHom.ext hall)
    refine ⟨cut (piece n) f, ?_, hf⟩
    intro i hi
    simp [cut_val, hi]

/-- An affirmative answer attaining the maximum possible free rank. -/
theorem kourovka_21_13 :
    ∃ H : AddSubgroup (ℕ → ℤ), Module.Free ℤ (H →+ ℤ) ∧
      Module.rank ℤ (H →+ ℤ) = 2 ^ (2 ^ Cardinal.aleph0 : Cardinal) :=
  ⟨G, full_rank spanning⟩

end MaxDual

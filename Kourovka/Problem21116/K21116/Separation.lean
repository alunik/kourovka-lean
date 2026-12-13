import Mathlib

namespace K21116

open FreeGroup (of)

variable {ι : Type}

/- The next two finite-path lemmas are adapted from the local Kourovka 14.8
   development, K148/Hopf.lean (`extendSteps` and `finitePath`). -/
/-- On a finite set of vertices, complete each generator's partial left action
to a permutation. The free group acts by the resulting permutations. -/
private theorem extendSteps (s : Finset (FreeGroup ι)) :
    ∃ ρ : FreeGroup ι →* Equiv.Perm s, ∀ (a : ι) (p : s),
      of a * p.val ∈ s → (ρ (of a) p).val = of a * p.val := by
  have step (a : ι) : ∃ σ : Equiv.Perm s, ∀ p : s,
      of a * p.val ∈ s → (σ p).val = of a * p.val := by
    let D := {p : s // of a * p.val ∈ s}
    let tail : D → s := fun p => p.val
    let head : D → s := fun p => ⟨of a * p.val.val, p.property⟩
    have hinj : Function.Injective head := by
      intro p q hpq
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val hpq)))
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair tail head Subtype.val_injective hinj
    exact ⟨σ, fun p hp => congrArg Subtype.val (hσ ⟨p, hp⟩)⟩
  choose σ hσ using step
  refine ⟨FreeGroup.lift σ, ?_⟩
  intro a p hp
  rw [FreeGroup.lift_apply_of]
  exact hσ a p hp

/-- Each word acting on one vertex uses only finitely many intermediate
vertices. Any completion of the steps on a set containing them agrees there. -/
private theorem finitePath (x g : FreeGroup ι) :
    ∃ t : Finset (FreeGroup ι), ∀ (s : Finset (FreeGroup ι)), t ⊆ s →
      ∀ ρ : FreeGroup ι →* Equiv.Perm s,
        (∀ (a : ι) (p : s), of a * p.val ∈ s → (ρ (of a) p).val = of a * p.val) →
        ∀ p : s, p.val = g → (ρ x p).val = x * g := by
  classical
  induction x using FreeGroup.induction_on generalizing g with
  | one =>
    refine ⟨∅, ?_⟩
    intro s _ ρ _ p hp
    rw [map_one, Equiv.Perm.one_apply, one_mul, hp]
  | of a =>
    refine ⟨{of a * g}, ?_⟩
    intro s hs ρ hρ p hp
    subst g
    exact hρ a p (hs (Finset.mem_singleton_self _))
  | inv_of a _ =>
    refine ⟨{(of a)⁻¹ * g}, ?_⟩
    intro s hs ρ hρ p hp
    subst g
    let q : s := ⟨(of a)⁻¹ * p.val, hs (Finset.mem_singleton_self _)⟩
    have he : of a * q.val = p.val := mul_inv_cancel_left _ _
    have hq : ρ (of a) q = p :=
      Subtype.ext ((hρ a q (he.symm ▸ p.property)).trans he)
    have hinv : (ρ (of a))⁻¹ p = q := Equiv.Perm.inv_eq_iff_eq.mpr hq.symm
    rw [map_inv, hinv]
  | mul x y ix iy =>
    obtain ⟨tx, hx⟩ := ix (y * g)
    obtain ⟨ty, hy⟩ := iy g
    refine ⟨tx ∪ ty, ?_⟩
    intro s hs ρ hρ p hp
    obtain ⟨hsx, hsy⟩ := Finset.union_subset_iff.mp hs
    rw [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    exact hx s hsx ρ hρ _ (hy s hsy ρ hρ p hp)

/-- In every tail of this sequence of finite actions, a pair of distinct
words can be distinguished by their action on the identity vertex. -/
theorem separation :
    ∃ (X : ℕ → Type) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Nontrivial (X i))
      (ρ : ∀ i, FreeGroup Bool →* Equiv.Perm (X i)),
      ∀ a b : FreeGroup Bool, ∀ n : ℕ, (∀ i, n ≤ i → ρ i a = ρ i b) → a = b := by
  classical
  have : Countable (FreeGroup Bool) := inferInstanceAs (Countable (Quot _))
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset (FreeGroup Bool))
  -- Repeat each finite set cofinally, adjoining two distinct vertices.
  let s (i : ℕ) := insert (1 : FreeGroup Bool) (insert (of false) (f (Nat.unpair i).1))
  have hn (i : ℕ) : Nontrivial ↥(s i) := by
    let p : s i := ⟨of false, by simp [s]⟩
    let q : s i := ⟨1, Finset.mem_insert_self _ _⟩
    exact ⟨⟨p, q, fun h => FreeGroup.of_ne_one false (congrArg Subtype.val h)⟩⟩
  choose ρ hρ using fun i => extendSteps (s i)
  refine ⟨fun i => ↥(s i), fun _ => inferInstance, hn, ρ, ?_⟩
  intro a b n hab
  obtain ⟨ta, ha⟩ := finitePath a 1
  obtain ⟨tb, hb⟩ := finitePath b 1
  obtain ⟨k, hk⟩ := hf (ta ∪ tb)
  let i := Nat.pair k n
  have hs : ta ∪ tb ⊆ s i := by
    simp only [s, i, Nat.unpair_pair, hk]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  obtain ⟨hsa, hsb⟩ := Finset.union_subset_iff.mp hs
  let p : s i := ⟨1, Finset.mem_insert_self _ _⟩
  have ea := ha (s i) hsa (ρ i) (hρ i) p rfl
  have eb := hb (s i) hsb (ρ i) (hρ i) p rfl
  have eq : ρ i a = ρ i b := hab i (Nat.right_le_pair _ _)
  rw [mul_one, eq] at ea
  rw [mul_one] at eb
  exact ea.symm.trans eb

end K21116

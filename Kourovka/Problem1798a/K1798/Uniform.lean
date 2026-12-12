import Mathlib

namespace K1798

universe u

/- A sequence of normal subgroups, each missing just its own witness, would
   encode the power set of the natural numbers by taking intersections. -/
private theorem normal_diagonal {H : Type u} [Group H]
    (hc : Countable {D : Subgroup H // D.Normal})
    (w : ℕ → H) (D : ℕ → Subgroup H) (hn : ∀ i, (D i).Normal)
    (hdiag : ∀ i, w i ∉ D i) (hoff : ∀ i j, i ≠ j → w i ∈ D j) : False := by
  let F : Set ℕ → {D : Subgroup H // D.Normal} := fun S =>
    ⟨⨅ i : S, D i.val, Subgroup.normal_iInf_normal (fun i : S => hn i.val)⟩
  have test (S : Set ℕ) (i : ℕ) : w i ∈ (F S).val ↔ i ∉ S := by
    change w i ∈ (⨅ j : S, D j.val) ↔ i ∉ S
    rw [Subgroup.mem_iInf]
    constructor
    · intro h hi
      exact hdiag i (h ⟨i, hi⟩)
    · intro hi j
      exact hoff i j.val (fun e => hi (e.symm ▸ j.property))
  have hinj : Function.Injective F := by
    intro S T h
    apply Set.ext
    intro i
    apply not_iff_not.mp
    rw [← test S i, ← test T i, h]
  obtain ⟨f, hf⟩ := @Countable.exists_injective_nat {D : Subgroup H // D.Normal} hc
  exact Function.cantor_injective (f ∘ F) (hf.comp hinj)

/-- In a subgroup of functions with only countably many normal subgroups,
finitely many evaluations control the ranges of all bounded functions vanishing
there, uniformly along an ascending sequence of normal subgroups. -/
theorem uniform {G : Type u} [Group G] (N : ℕ → Subgroup G)
    (hn : ∀ i, (N i).Normal) (hmono : Monotone N) (P : Subgroup (G → G))
    (hc : Countable {D : Subgroup P // D.Normal}) :
    ∃ B : Finset G, ∃ j : ℕ, ∀ w : G → G, w ∈ P → (∃ i, ∀ t, w t ∈ N i) →
      (∀ b ∈ B, w b = 1) → ∀ t, w t ∈ N j := by
  classical
  by_contra h
  have bad (r : Finset G × ℕ) :
      ∃ w : P, ∃ t : G, ∃ k : ℕ, (∀ x, w.val x ∈ N k) ∧
        (∀ b ∈ r.1, w.val b = 1) ∧ w.val t ∉ N r.2 := by
    by_contra no
    apply h
    refine ⟨r.1, r.2, ?_⟩
    intro w hw hbounded hzero t
    obtain ⟨k, hk⟩ := hbounded
    by_contra ht
    exact no ⟨⟨w, hw⟩, t, k, hk, hzero, ht⟩
  choose w t k hw using bad
  -- The state remembers all earlier test points and a common bound on earlier ranges.
  let s : ℕ → Finset G × ℕ :=
    Nat.rec (motive := fun _ => Finset G × ℕ) (∅, 0)
      (fun _ r => (insert (t r) r.1, max r.2 (k r)))
  have hs : Monotone s := by
    apply monotone_nat_of_le_succ
    intro i
    exact ⟨Finset.subset_insert (t (s i)) (s i).1, le_max_left (s i).2 (k (s i))⟩
  have htest (i : ℕ) : t (s i) ∈ (s (i + 1)).1 :=
    Finset.mem_insert_self (t (s i)) (s i).1
  have hbound (i : ℕ) : k (s i) ≤ (s (i + 1)).2 :=
    le_max_right (s i).2 (k (s i))
  let ev (j : ℕ) : P →* G :=
    (Pi.evalMonoidHom (fun _ : G => G) (t (s j))).comp P.subtype
  let D (j : ℕ) : Subgroup P := (N (s j).2).comap (ev j)
  refine normal_diagonal hc (fun i => w (s i)) D
    (fun j => (hn (s j).2).comap (ev j)) (fun i => (hw (s i)).2.2) ?_
  intro i j hne
  change (w (s i)).val (t (s j)) ∈ N (s j).2
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : k (s i) ≤ (s j).2 :=
      (hbound i).trans (hs (Nat.succ_le_of_lt hij)).2
    exact hmono hle ((hw (s i)).1 _)
  · have ht : t (s j) ∈ (s i).1 := (hs (Nat.succ_le_of_lt hji)).1 (htest j)
    rw [(hw (s i)).2.1 _ ht]
    exact (N (s j).2).one_mem

end K1798

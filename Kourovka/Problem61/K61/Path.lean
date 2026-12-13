import K61.Classification

/-! Countable groups can use a single sequence of finite stages. -/

namespace K61

universe u

variable {G : Type u} [Group G]

/-- An admissible cover of a countable group contains a covering path
starting at any prescribed stage. -/
theorem path_from_stage [Countable G] {D : Set (Subgroup G)} (hD : Admissible D)
    (H₀ : D) : ∃ F : ℕ → D, F 0 = H₀ ∧ (∀ x : G, ∃ i, x ∈ (F i).val) ∧
      (∀ i, Diag (F i).val (F (i + 1)).val) := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have grow (H : D) (x : G) : ∃ L : D, x ∈ L.val ∧ Diag H.val L.val := by
    obtain ⟨K, hK, d⟩ := hD.2 H.val H.property
    obtain ⟨L, hL, h⟩ := cover_finite hD.1 ((hD.1.1 K hK).insert x)
    have i : K ≤ L := fun _ hy => h (Set.mem_insert_of_mem x hy)
    refine ⟨⟨L, hL⟩, h (Set.mem_insert x _), d.1.trans i, ?_⟩
    intro a
    obtain ⟨t, ht, hdiag⟩ := d.2 a
    exact ⟨fun j => Subgroup.inclusion i (t j),
      (congrArg (Subgroup.inclusion i) ht).trans (map_one _), hdiag⟩
  choose step hstep hdiag using grow
  let F : ℕ → D := Nat.rec (motive := fun _ => D) H₀ (fun n H => step H (e n))
  refine ⟨F, rfl, ?_, fun n => hdiag (F n) (e n)⟩
  intro x
  obtain ⟨n, rfl⟩ := he x
  exact ⟨n + 1, hstep (F n) (e n)⟩

/-- The stages of any covering path form a directed admissible family. -/
theorem path_admissible (F : ℕ → Subgroup G) (hfin : ∀ i, (F i : Set G).Finite)
    (hcover : ∀ x : G, ∃ i, x ∈ F i) (hd : ∀ i, Diag (F i) (F (i + 1))) :
    Admissible (Set.range F) := by
  have inc : Monotone F := monotone_nat_of_le_succ fun i => (hd i).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hfin i
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨F i, ⟨i, rfl⟩, hi⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨F (max i j), ⟨_, rfl⟩, inc (le_max_left _ _), inc (le_max_right _ _)⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨F (i + 1), ⟨_, rfl⟩, hd i⟩

/-- The construction theorem for countable groups, including finite ones.
The stages may repeat, and each immediate transition passes the diagonal test. -/
theorem countable_path (G : Type u) [Group G] [Countable G] :
    (LocFin G ∧ Weak G) ↔ ∃ F : ℕ → Subgroup G,
      (∀ i, (F i : Set G).Finite) ∧ (∀ x : G, ∃ i, x ∈ F i) ∧
      (∀ i, Diag (F i) (F (i + 1))) := by
  rw [classification G]
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨H, hH, _⟩ := hD.1.2.1 1
    obtain ⟨F, _, hcover, hd⟩ := path_from_stage hD ⟨H, hH⟩
    exact ⟨fun n => (F n).val, fun n => hD.1.1 _ (F n).property, hcover, hd⟩
  · rintro ⟨F, hfin, hcover, hd⟩
    exact ⟨Set.range F, path_admissible F hfin hcover hd⟩

end K61

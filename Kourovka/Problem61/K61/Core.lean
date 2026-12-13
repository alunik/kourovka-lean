import K61.Defs

namespace K61

universe u
variable {G : Type u} [Group G]

private theorem conjugate (a b : G) : a = b * a * b⁻¹ ↔ Commute a b :=
  eq_mul_inv_iff_mul_eq

private theorem powers_commute {x y k : G} (h : Commute x k)
    (hy : y ∈ Subgroup.zpowers x) : Commute y k := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact h.zpow_left n

/-- The distinguished coordinate identifies the preimage of every diagonal point. -/
theorem diag_iff_sep (H K : Subgroup G) : Diag H K ↔ Sep H K := by
  classical
  constructor
  · rintro ⟨i, hd⟩
    refine ⟨i, ?_⟩
    intro x h ho
    obtain ⟨t, h₀, ht⟩ := hd x
    obtain ⟨y, hy⟩ := (ht x).mp (Subgroup.mem_zpowers _)
    have e : (x : G) = y := by simpa [h₀] using hy none
    have ht' : ∀ j, Commute (x : G) (t j : G) := by
      intro j
      exact (conjugate _ _).mp (by simpa only [← e] using hy j)
    by_contra hn
    apply ho
    refine (ht h).mpr ⟨h, fun j => (conjugate _ _).mpr ?_⟩
    exact Classical.byContradiction fun hj => hn ⟨t j, ht' j, hj⟩
  · rintro ⟨i, hs⟩
    refine ⟨i, fun x => ?_⟩
    have witnesses (h : H) : ∃ k : K, Commute (x : G) (k : G) ∧
        ((h : G) ∉ Subgroup.zpowers (x : G) → ¬ Commute (h : G) (k : G)) := by
      by_cases ho : (h : G) ∈ Subgroup.zpowers (x : G)
      · exact ⟨1, Commute.one_right _, fun hf => (hf ho).elim⟩
      · obtain ⟨k, hk, hk'⟩ := hs x h ho
        exact ⟨k, hk, fun _ => hk'⟩
    choose f hf hf' using witnesses
    let t : Option H → K := fun j => j.elim 1 f
    refine ⟨t, rfl, fun h => ⟨fun hh => ⟨h, ?_⟩, ?_⟩⟩
    · rintro (_ | j)
      · simp [t]
      · exact (conjugate _ _).mpr (powers_commute (hf j) hh)
    · rintro ⟨y, hy⟩
      have e : (h : G) = y := by simpa [t] using hy none
      by_contra ho
      apply hf' h ho
      exact (conjugate (h : G) (t (some h) : G)).mp (by simpa only [← e] using hy (some h))

/-- Cyclic subgroups suffice, including the degenerate case where one is all of G. -/
theorem weak_iff : Weak G ↔ ∀ x h : G, h ∉ Subgroup.zpowers x →
    ∃ k : G, Commute x k ∧ ¬ Commute h k := by
  classical
  constructor
  · intro hw x h ho
    by_contra hn
    have proper : Subgroup.zpowers x ≠ ⊤ := by
      intro he
      exact ho (by rw [he]; exact Subgroup.mem_top _)
    apply ho
    apply hw _ proper x (Subgroup.mem_zpowers _)
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hx : Commute x k := Subgroup.mem_centralizer_iff.mp hk x (Set.mem_singleton x)
    have ch : Commute h k := Classical.byContradiction fun hh => hn ⟨k, hx, hh⟩
    exact ch.symm.eq
  · intro hs L _ x hx h hh
    apply (Subgroup.zpowers_le.mpr hx)
    by_contra ho
    obtain ⟨k, hxk, hhk⟩ := hs x h ho
    have hk : k ∈ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      exact hxk.eq
    exact hhk (Subgroup.mem_centralizer_iff.mp hh k hk).symm

/-- Adjoin witnesses in one finite extension, for every pair in H at once. -/
theorem extension (hl : LocFin G) (hw : Weak G) (H : Subgroup G)
    (hH : (H : Set G).Finite) : ∃ K : Subgroup G, (K : Set G).Finite ∧ Diag H K := by
  classical
  let _ : Finite H := hH
  have chooseK (p : H × H) : ∃ k : G, (p.2 : G) ∉ Subgroup.zpowers (p.1 : G) →
      Commute (p.1 : G) k ∧ ¬ Commute (p.2 : G) k := by
    by_cases h : (p.2 : G) ∈ Subgroup.zpowers (p.1 : G)
    · exact ⟨1, fun h' => (h' h).elim⟩
    · obtain ⟨k, hk⟩ := weak_iff.mp hw _ _ h
      exact ⟨k, fun _ => hk⟩
  choose f hf using chooseK
  let s := (H : Set G) ∪ Set.range f
  refine ⟨Subgroup.closure s, hl s (hH.union (Set.finite_range f)), (diag_iff_sep _ _).mpr ?_⟩
  refine ⟨fun _ h => Subgroup.subset_closure (Or.inl h), ?_⟩
  intro x h ho
  exact ⟨⟨f (x,h), Subgroup.subset_closure (Or.inr ⟨(x,h), rfl⟩)⟩, hf (x,h) ho⟩

end K61

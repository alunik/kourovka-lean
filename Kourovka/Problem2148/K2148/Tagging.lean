import K2148.Weights

/-!
# Recovering the network from global tag coverage

Partition mark occurrences first by triangle and then by coset.
Exact coverage of the two ends of each edge and of each terminal makes
each tag belong to exactly one resulting site. These sites supply the
maps used in the weighted fan, including in the presence of loops.
-/

namespace K2148.Correction

open Finset

variable {C D I : Type}

/-- Forget the cosets, keeping all occurrences across all triangles. -/
def allTags {k : List ℤ} {g : ℕ} (rows : Row k g → List (C × Tag D (Fin k.length))) :
    Multiset (Tag D (Fin k.length)) :=
  ∑ t, (↑((rows t).map Prod.snd) : Multiset _)

/-- One outgoing end, one incoming end and one occurrence of each terminal. -/
def totalTags (D I : Type) [Fintype D] [Fintype I] : Multiset (Tag D I) :=
  ((univ : Finset D).val.map Tag.outEdge) +
  ((univ : Finset D).val.map Tag.inEdge) +
  ((univ : Finset I).val.map Tag.terminal)

section Partition

variable [DecidableEq C]

theorem row_partition (l : List (C × Tag D I)) :
    (∑ x ∈ support l, tagsAt x l) = ↑(l.map Prod.snd) := by
  induction l with
  | nil => simp [support]
  | cons p l ih =>
    obtain ⟨c,t⟩ := p
    have hs : support ((c,t) :: l) = insert c (support l) := by simp [support]
    have hkeep : (∑ x ∈ insert c (support l), tagsAt x l) =
        ∑ x ∈ support l, tagsAt x l := by
      by_cases hc : c ∈ support l
      · rw [insert_eq_of_mem hc]
      · rw [sum_insert hc, tagsAt_absent hc, zero_add]
    rw [hs]
    simp only [tagsAt, sum_add_distrib, hkeep, ih]
    simp

theorem site_partition {k : List ℤ} {g : ℕ} (rows : Row k g → List (C × Tag D (Fin k.length))) :
    (∑ v : Site rows, tagsAt v.2.val (rows v.1)) = allTags rows := by
  rw [Fintype.sum_sigma, allTags]
  apply sum_congr rfl
  intro t _
  have h := row_partition (rows t)
  rw [← sum_attach] at h
  exact h

end Partition

section Coverage

variable [Fintype D] [Fintype I]

theorem mem_totalTags (t : Tag D I) : t ∈ totalTags D I := by
  cases t <;> simp [totalTags]

theorem totalTags_nodup (D I : Type) [Fintype D] [Fintype I] : (totalTags D I).Nodup := by
  rw [totalTags, Multiset.nodup_add, Multiset.nodup_add]
  refine ⟨⟨Multiset.Nodup.map (fun _ _ h => Tag.outEdge.inj h) univ.nodup,
    Multiset.Nodup.map (fun _ _ h => Tag.inEdge.inj h) univ.nodup, ?_⟩,
    Multiset.Nodup.map (fun _ _ h => Tag.terminal.inj h) univ.nodup, ?_⟩
  · rw [Multiset.disjoint_left]
    intro t h₁ h₂
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h₁
    obtain ⟨j, _, he⟩ := Multiset.mem_map.mp h₂
    cases he
  · rw [Multiset.disjoint_left]
    intro t h₁ h₂
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h₂
    rcases Multiset.mem_add.mp h₁ with h | h <;>
      obtain ⟨j, _, he⟩ := Multiset.mem_map.mp h <;> cases he

variable {V : Type} [DecidableEq V]

theorem localize_tags (loc : Tag D I → V) (v : V) :
    (totalTags D I).filter (fun t => loc t = v) =
      incident (fun e => loc (.outEdge e)) (fun e => loc (.inEdge e))
        (fun i => loc (.terminal i)) v := by
  simp only [totalTags, incident, Multiset.filter_add, Multiset.filter_map, filter_val,
    Function.comp_def]

/-- Each tag is located at its unique site. The proof uses the total
multiplicity one separately for each edge end and terminal. -/
theorem locate_tags [Fintype V] (marks : V → Multiset (Tag D I))
    (hcover : (∑ v, marks v) = totalTags D I) :
    ∃ loc : Tag D I → V, ∀ v, marks v =
      incident (fun e => loc (.outEdge e)) (fun e => loc (.inEdge e))
        (fun i => loc (.terminal i)) v := by
  classical
  have hex : ∀ t : Tag D I, ∃ v : V, t ∈ marks v := by
    intro t
    have h := mem_totalTags t
    rw [← hcover, Multiset.mem_sum] at h
    obtain ⟨v, _, hv⟩ := h
    exact ⟨v, hv⟩
  choose loc hloc using hex
  refine ⟨loc, fun v => ?_⟩
  rw [← localize_tags]
  apply Multiset.ext.mpr
  intro t
  have hone := Multiset.count_eq_one_of_mem (totalTags_nodup D I) (mem_totalTags t)
  have hsum : (∑ w, (marks w).count t) = 1 := by
    rw [← Multiset.count_sum', hcover, hone]
  have hp : 0 < (marks (loc t)).count t := Multiset.count_pos.mpr (hloc t)
  rw [← sum_erase_add _ _ (mem_univ (loc t))] at hsum
  rw [Multiset.count_filter, hone]
  by_cases he : loc t = v
  · subst v
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right he]
    have hl : (marks v).count t ≤ ∑ w ∈ univ.erase (loc t), (marks w).count t :=
      single_le_sum (f := fun w => (marks w).count t) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨Ne.symm he, mem_univ v⟩)
    omega

end Coverage

variable [DecidableEq C] [Fintype D]

/-- Geometric area bounds on the rows together with exact tag coverage
produce a weighted fan. No endpoint functions have to be supplied. -/
theorem network_of_rows {k : List ℤ} {g : ℕ} {n B : ℝ}
    (rows : Row k g → List (C × Tag D (Fin k.length))) (F : D → ℝ)
    (hcover : allTags (k := k) (g := g) rows = totalTags D (Fin k.length))
    (ht : ∀ t, (∑ x ∈ support (rows t),
      |weightAt F (fun i => n * (k.get i : ℝ)) (rows t) x|) ≤ B) :
    ∃ w : WeightedFan C D k n B g, w.rows = rows := by
  obtain ⟨loc, hloc⟩ := locate_tags (fun v : Site rows => tagsAt v.2.val (rows v.1))
    ((site_partition rows).trans hcover)
  exact ⟨⟨rows, fun e => loc (.outEdge e), fun e => loc (.inEdge e),
    fun i => loc (.terminal i), F, hloc, ht⟩, rfl⟩

end K2148.Correction

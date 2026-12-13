import K61.Defs

namespace K61

universe u

variable {G : Type u} [Group G] {H K : Subgroup G}

/-- A proper subgroup of a finite group has at most half the elements. -/
private theorem two_mul_card_le {L J : Subgroup G} [Finite J] (h : L < J) :
    2 * Nat.card L ≤ Nat.card J := by
  have hlt := Subgroup.card_lt_of_lt h
  have hd : Nat.card L ∣ Nat.card J - Nat.card L :=
    Nat.dvd_sub (Subgroup.card_dvd_of_le h.le) dvd_rfl
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  omega

/-- Each extra witness cuts down the current subgroup, preserving all powers of x. -/
private theorem shrink [Finite H] (s : Sep H K) (x : H)
    (J : Subgroup G) (hJ : J ≤ H) (hx : (x : G) ∈ J) :
    ∃ l : List K, 2 ^ l.length * Nat.card (Subgroup.zpowers (x : G)) ≤ Nat.card J ∧
      ∀ h : G, h ∈ J → (h ∈ Subgroup.zpowers (x : G) ↔
        ∀ k ∈ l, Commute h (k : G)) := by
  classical
  let _ : Finite J := Finite.of_injective (Subgroup.inclusion hJ)
    (Subgroup.inclusion_injective hJ)
  have hCJ : Subgroup.zpowers (x : G) ≤ J := Subgroup.zpowers_le.mpr hx
  by_cases stop : J ≤ Subgroup.zpowers (x : G)
  · refine ⟨[], ?_, ?_⟩
    · rw [le_antisymm stop hCJ]
      simp
    · intro h hh
      simp [stop hh]
  · obtain ⟨g, hg, hgo⟩ := Set.not_subset.mp
      (show ¬ (J : Set G) ⊆ (Subgroup.zpowers (x : G) : Set G) from stop)
    obtain ⟨k, hxk, hgk⟩ := s.2 x ⟨g, hJ hg⟩ hgo
    let L := J ⊓ Subgroup.centralizer ({(k : G)} : Set G)
    have hxL : (x : G) ∈ L := ⟨hx, Subgroup.mem_centralizer_singleton_iff.mpr hxk⟩
    have hCL : Subgroup.zpowers (x : G) ≤ L := Subgroup.zpowers_le.mpr hxL
    have proper : L < J := lt_of_le_not_ge inf_le_left fun hle =>
      hgk (Subgroup.mem_centralizer_singleton_iff.mp (hle hg).2)
    have hlt : Nat.card L < Nat.card J := Subgroup.card_lt_of_lt proper
    obtain ⟨l, hl, test⟩ := shrink s x L (proper.le.trans hJ) hxL
    refine ⟨k :: l, ?_, ?_⟩
    · rw [List.length_cons, pow_succ', Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 2 hl).trans (two_mul_card_le proper)
    · intro h hh
      constructor
      · intro hc a ha
        rcases List.mem_cons.mp ha with rfl | hal
        · exact Subgroup.mem_centralizer_singleton_iff.mp (hCL hc).2
        · exact (test h (hCL hc)).mp hc a hal
      · intro comm
        have hhL : h ∈ L := ⟨hh, Subgroup.mem_centralizer_singleton_iff.mpr
          (comm k (by simp))⟩
        exact (test h hhL).mpr fun a ha => comm a (List.mem_cons_of_mem k ha)
termination_by Nat.card J
decreasing_by exact hlt

/-- The number of separating witnesses is at most the base-two logarithm
of the index of the cyclic subgroup in H. -/
theorem bound [Finite H] (s : Sep H K) (x : H) :
    ∃ l : List K, 2 ^ l.length * Nat.card (Subgroup.zpowers (x : G)) ≤ Nat.card H ∧
      ∀ h : H, ((h : G) ∈ Subgroup.zpowers (x : G) ↔
        ∀ k ∈ l, Commute (h : G) (k : G)) := by
  obtain ⟨l, hl, test⟩ := shrink s x H le_rfl x.property
  exact ⟨l, hl, fun h => test h h.property⟩

end K61

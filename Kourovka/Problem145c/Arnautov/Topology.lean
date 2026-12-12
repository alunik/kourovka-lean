import Mathlib.Topology.Algebra.FilterBasis

/-!
# Descending subgroup bases and covers of group topologies

Mathlib orders topologies by reverse inclusion, so the topology with smaller
basic neighbourhoods is lower in the order.
-/

open Filter

namespace Arnautov

variable {G : Type} [Group G]
variable (A : ℕ → Subgroup G) (hd : Antitone A)
  (hc : ∀ g : G, ∃ n, ∀ h ∈ A n, Commute g h)

@[instance_reducible] private def tailBasis : GroupFilterBasis G where
  sets := Set.range fun n => (A n : Set G)
  nonempty := ⟨_, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨_, ⟨max m n, rfl⟩, ?_⟩
    exact fun _ hx => ⟨hd (le_max_left m n) hx, hd (le_max_right m n) hx⟩
  one' := by
    rintro _ ⟨n, rfl⟩
    exact (A n).one_mem
  mul' := by
    rintro _ ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (A n).mul_mem hx hy
  inv' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, fun _ hx => (A n).inv_mem hx⟩
  conj' := by
    rintro g _ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hc g
    refine ⟨_, ⟨max m n, rfl⟩, ?_⟩
    intro h hh
    change g * h * g⁻¹ ∈ A n
    rw [(hm h (hd (le_max_left m n) hh)).eq, mul_inv_cancel_right]
    exact hd (le_max_right m n) hh

/-- The group topology with the subgroups A n as a basis at the identity. -/
@[instance_reducible] def tailTop : TopologicalSpace G := (tailBasis A hd hc).topology

theorem tailTop_group : @IsTopologicalGroup G (tailTop A hd hc) _ :=
  (tailBasis A hd hc).isTopologicalGroup

theorem tailTop_mem_iff {U : Set G} :
    U ∈ @nhds G (tailTop A hd hc) 1 ↔ ∃ n, (A n : Set G) ⊆ U := by
  rw [tailTop, (tailBasis A hd hc).nhds_one_hasBasis.mem_iff]
  constructor
  · rintro ⟨V, ⟨n, rfl⟩, hV⟩
    exact ⟨n, hV⟩
  · rintro ⟨n, h⟩
    exact ⟨_, ⟨n, rfl⟩, h⟩

theorem tailTop_mem (n : ℕ) :
    (A n : Set G) ∈ @nhds G (tailTop A hd hc) 1 :=
  (tailTop_mem_iff A hd hc).mpr ⟨n, Set.Subset.rfl⟩

theorem tailTop_t2 (h : ∀ g : G, (∀ n, g ∈ A n) → g = 1) :
    @T2Space G (tailTop A hd hc) := by
  let := tailTop A hd hc
  let := tailTop_group A hd hc
  apply IsTopologicalGroup.t2Space_of_one_sep
  intro g hg
  obtain ⟨n, hn⟩ := not_forall.mp (mt (h g) hg)
  exact ⟨_, tailTop_mem A hd hc n, hn⟩

private theorem le_of_one {s t : TopologicalSpace G} (hs : @IsTopologicalGroup G s _)
    (ht : @IsTopologicalGroup G t _) (h : @nhds G s 1 ≤ @nhds G t 1) : s ≤ t := by
  apply le_of_nhds_le_nhds
  intro x
  rw [← @map_mul_left_nhds_one G s _ hs x, ← @map_mul_left_nhds_one G t _ ht x]
  exact Filter.map_mono h

variable (C : ℕ → Subgroup G) (hd' : Antitone C)
  (hc' : ∀ g : G, ∃ n, ∀ h ∈ C n, Commute g h)

theorem tailTop_lt (h : ∀ n, C n ≤ A n)
    (hs : ∃ n, ∀ m, ∃ g ∈ A m, g ∉ C n) :
    tailTop C hd' hc' < tailTop A hd hc := by
  refine lt_of_le_not_ge (le_of_one (tailTop_group C hd' hc') (tailTop_group A hd hc) ?_) ?_
  · intro U hU
    obtain ⟨n, hn⟩ := (tailTop_mem_iff A hd hc).mp hU
    exact (tailTop_mem_iff C hd' hc').mpr ⟨n, fun _ hx => hn (h n hx)⟩
  · intro hle
    obtain ⟨n, hn⟩ := hs
    obtain ⟨m, hm⟩ := (tailTop_mem_iff A hd hc).mp (nhds_mono hle (tailTop_mem C hd' hc' n))
    obtain ⟨g, hg, hg'⟩ := hn m
    exact hg' (hm hg)

/-- A fixed subgroup cuts each coarse basic subgroup into two double cosets.
Every intermediate group topology agrees with an endpoint. -/
theorem tailTop_no_between (B : Subgroup G) (hi : ∀ n, C n = A n ⊓ B)
    (hcos : ∀ n, ∀ g ∈ A n, g ∉ C n → ∀ h ∈ A n, h ∉ C n →
      ∃ l ∈ C n, ∃ r ∈ C n, h = l * g * r)
    (t : TopologicalSpace G) (ht : @IsTopologicalGroup G t _) :
    ¬(tailTop C hd' hc' < t ∧ t < tailTop A hd hc) := by
  let := t
  let := ht
  rintro ⟨hCt, htA⟩
  have hA (n : ℕ) : (A n : Set G) ∈ @nhds G t 1 :=
    nhds_mono htA.le (tailTop_mem A hd hc n)
  have hB : (B : Set G) ∉ @nhds G t 1 := by
    intro hB
    apply hCt.not_ge
    apply le_of_one ht (tailTop_group C hd' hc')
    intro U hU
    obtain ⟨n, hn⟩ := (tailTop_mem_iff C hd' hc').mp hU
    rw [hi n] at hn
    exact mem_of_superset (inter_mem (hA n) hB) hn
  apply htA.not_ge
  apply le_of_one (tailTop_group A hd hc) ht
  intro U hU
  obtain ⟨W, hW, h4⟩ := exists_nhds_one_split4 hU
  obtain ⟨n, hn⟩ := (tailTop_mem_iff C hd' hc').mp (nhds_mono hCt.le hW)
  have hex : ¬ (W ∩ (A n : Set G)) ⊆ (B : Set G) :=
    fun h => hB (mem_of_superset (inter_mem hW (hA n)) h)
  obtain ⟨g, ⟨hgW, hgA⟩, hgB⟩ := Set.not_subset.mp hex
  have hgC : g ∉ C n := by
    rw [hi n]
    exact fun h => hgB h.2
  apply (tailTop_mem_iff A hd hc).mpr
  refine ⟨n, ?_⟩
  intro x hx
  have h1 : (1 : G) ∈ W := mem_of_mem_nhds hW
  by_cases hxC : x ∈ C n
  · simpa only [mul_one] using h4 (hn hxC) h1 h1 h1
  · obtain ⟨l, hl, r, hr, rfl⟩ := hcos n g hgA hgC x hx hxC
    simpa only [mul_one] using h4 (hn hl) hgW (hn hr) h1

end Arnautov

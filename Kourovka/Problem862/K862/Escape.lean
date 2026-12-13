import K862.Defs
import Mathlib.Topology.Compactness.LocallyFinite

/-! Escape from compact sets in a locally compact group. -/

set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
universe u
namespace K862

variable {G : Type u} [TopologicalSpace G]

/-- Select points in prescribed unbounded sets, separated by a common neighbourhood. -/
theorem selectSeparated [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] (A : ℕ → Set G)
    (large : ∀ n (C : Set G), IsCompact C → ∃ x ∈ A n, x ∉ C) :
    ∃ x : ℕ → G, (∀ i, x i ∈ A i) ∧ LocallyFinite (fun i => ({x i} : Set G)) := by
  classical
  obtain ⟨V, hc, hv⟩ := exists_compact_mem_nhds (1 : G)
  have step (n : ℕ) (s : Finset G) :
      ∃ x ∈ A n, x ∉ ((s : Set G) * V⁻¹) * V :=
    large n _ ((s.finite_toSet.isCompact.mul hc.inv).mul hc)
  let pick (n : ℕ) (s : Finset G) : G := Classical.choose (step n s)
  let earlier : ℕ → Finset G := Nat.rec ∅ fun n s => insert (pick n s) s
  let x (n : ℕ) := pick n (earlier n)
  have prev (i j : ℕ) (h : i < j) : x i ∈ earlier j := by
    induction j with
    | zero => exact False.elim (Nat.not_lt_zero i h)
    | succ j ih =>
      change x i ∈ insert (x j) (earlier j)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hij
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih hij)
  refine ⟨x, fun n => (Classical.choose_spec (step n (earlier n))).1, ?_⟩
  intro z
  let W : Set G := {z} * V
  refine ⟨W, singleton_mul_mem_nhds_of_nhds_one z hv, Set.Subsingleton.finite ?_⟩
  have sep {i j : ℕ} (h : i < j) (hi : x i ∈ W) (hj : x j ∈ W) : False := by
    obtain ⟨a, ha, v, hv', he⟩ := hi
    obtain ⟨b, hb, w, hw, he'⟩ := hj
    have ha' : a = z := ha
    have hb' : b = z := hb
    subst a
    subst b
    apply (Classical.choose_spec (step j (earlier j))).2
    refine ⟨z, ?_, w, hw, he'⟩
    exact ⟨x i, prev i j h, v⁻¹, inv_mem_inv.2 hv', by rw [← he]; exact mul_inv_cancel_right z v⟩
  intro i hi j hj
  have hi' : x i ∈ W := by simpa using hi
  have hj' : x j ∈ W := by simpa using hj
  exact le_antisymm (le_of_not_gt fun h => sep h hj' hi')
    (le_of_not_gt fun h => sep h hi' hj')

/-- Exclude every selected point outside a specified set, keeping that set inside. -/
theorem openAvoiding [T2Space G] {x : ℕ → G}
    (hf : LocallyFinite (fun i => ({x i} : Set G))) (S : Set G) :
    ∃ U : Set G, IsOpen U ∧ S ⊆ U ∧ ∀ i, x i ∈ U → x i ∈ S := by
  let B (i : ℕ) := ({x i} : Set G) \ S
  have hb : LocallyFinite B := hf.subset (fun _ => sdiff_subset)
  have hclosed (i : ℕ) : IsClosed (B i) :=
    ((finite_singleton (x i)).subset sdiff_subset).isClosed
  refine ⟨(⋃ i, B i)ᶜ, (hb.isClosed_iUnion hclosed).isOpen_compl, ?_, ?_⟩
  · intro y hy hy'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
    exact hi.2 hy
  · intro i hi
    by_contra hn
    exact hi (mem_iUnion.2 ⟨i, rfl, hn⟩)

/-- Compact sets miss all sufficiently late selected points. -/
theorem eventuallyOutside {x : ℕ → G}
    (hf : LocallyFinite (fun i => ({x i} : Set G))) {S : Set G} (hS : IsCompact S) :
    ∀ᶠ i in atTop, x i ∉ S := by
  obtain ⟨b, hb⟩ := (hf.finite_nonempty_inter_compact hS).bddAbove
  exact (eventually_gt_atTop b).mono fun i hi h => hi.not_ge (hb ⟨x i, rfl, h⟩)

/-- If K is noncompact and closed, no compact set bounds its difference from L. -/
theorem escapeDifference [Group G] [IsTopologicalGroup G] (K L : CN G) (hk : ¬ IsCompact (K.grp : Set G))
    (hn : ¬ K.grp ≤ L.grp) (C : Set G) (hc : IsCompact C) :
    ∃ x ∈ K.grp, x ∉ L.grp ∧ x ∉ C := by
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1
    (show ¬ (K.grp : Set G) ⊆ (L.grp : Set G) from hn)
  by_contra H
  have insideC {x : G} (hx : x ∈ K.grp) (hl : x ∉ L.grp) : x ∈ C := by
    by_contra h
    exact H ⟨x, hx, hl, h⟩
  apply hk
  apply (hc.union ((isCompact_singleton (x := b⁻¹)).mul hc)).of_isClosed_subset K.closed
  intro x hx
  by_cases hl : x ∈ L.grp
  · right
    have hbx : b * x ∉ L.grp := by
      intro h
      exact hb' (by simpa using L.grp.mul_mem h (L.grp.inv_mem hl))
    exact ⟨b⁻¹, rfl, b * x, insideC (K.grp.mul_mem hb hx) hbx, inv_mul_cancel_left b x⟩
  · exact Or.inl (insideC hx hl)

end K862

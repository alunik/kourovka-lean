import Mathlib

namespace K1798

open scoped commutatorElement

universe u

private theorem finite_chain_bound {G : Type*} [Group G] {ι : Type*} [Finite ι]
    {N : ℕ → Subgroup G} (hm : Monotone N) (f : ι → G)
    (hf : ∀ a, ∃ k, f a ∈ N k) : ∃ k, ∀ a, f a ∈ N k := by
  choose k hk using hf
  obtain ⟨m, hm'⟩ := (Set.finite_range k).bddAbove
  exact ⟨m, fun a => hm (hm' (Set.mem_range_self a)) (hk a)⟩

private theorem fg_chain_bound {G : Type*} [Group G] {N : ℕ → Subgroup G}
    (hm : Monotone N) (Z : Subgroup G) (hfg : Group.FG Z)
    (hz : ∀ z ∈ Z, ∃ k, z ∈ N k) : ∃ k, Z ≤ N k := by
  obtain ⟨S, hS, hfin⟩ := Z.fg_iff.mp ((Group.fg_iff_subgroup_fg Z).mp hfg)
  have := hfin.to_subtype
  have hs : S ⊆ Z := hS ▸ Subgroup.subset_closure
  obtain ⟨k, hk⟩ := finite_chain_bound hm (fun s : S => s.val)
    (fun s => hz _ (hs s.property))
  refine ⟨k, ?_⟩
  rw [← hS, Subgroup.closure_le]
  exact fun s h => hk ⟨s, h⟩

/-- A common bound on the intersection with a finite-index subgroup extends
to the whole subgroup using finitely many representatives. -/
private theorem coset_chain_bound {G : Type*} [Group G] {N : ℕ → Subgroup G}
    (hm : Monotone N) (L H : Subgroup G) [H.FiniteIndex]
    (hl : ∀ y ∈ L, ∃ k, y ∈ N k) (j : ℕ) (hj : L ⊓ H ≤ N j) :
    ∃ i, L ≤ N i := by
  obtain ⟨k, hk⟩ := finite_chain_bound hm
    (fun c : L ⧸ H.subgroupOf L => c.out.val) (fun c => hl _ c.out.property)
  refine ⟨max j k, ?_⟩
  intro y hy
  let x : L := ⟨y, hy⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf L) x
  have hrep := hk (QuotientGroup.mk x)
  change (QuotientGroup.mk x : L ⧸ H.subgroupOf L).out.val ∈ N k at hrep
  rw [ha] at hrep
  change y * a.val.val ∈ N k at hrep
  have ha' : a.val.val ∈ N j := hj ⟨a.val.property, a.property⟩
  have h := (N (max j k)).mul_mem (hm (le_max_right j k) hrep)
    ((N (max j k)).inv_mem (hm (le_max_left j k) ha'))
  rwa [mul_inv_cancel_right] at h

/-- If the image of the intersection with a finite-index subgroup is central
there modulo one term, finite generation of central subgroups gives a bound. -/
theorem central_bound {G : Type u} [Group G] (N : ℕ → Subgroup G)
    (_hn : ∀ i, (N i).Normal) (hm : Monotone N) (L : Subgroup G)
    (hl : ∀ y ∈ L, ∃ k, y ∈ N k) (n : ℕ) [hN : (N n).Normal]
    (H : Subgroup G) [H.FiniteIndex]
    (hc : ∀ y ∈ L, ∀ h ∈ H, ⁅y, h⁆ ∈ N n)
    (hf : ∀ Z : Subgroup (G ⧸ N n), Z ≤ H.map (QuotientGroup.mk' (N n)) →
      Z ≤ Subgroup.centralizer (H.map (QuotientGroup.mk' (N n)) : Set (G ⧸ N n)) →
      Group.FG Z) : ∃ i, L ≤ N i := by
  let q := QuotientGroup.mk' (N n)
  have hz : Group.FG ((L ⊓ H).map q) := by
    apply hf _ (Subgroup.map_mono inf_le_right)
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hz
    apply Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr
    intro t ht
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp ht
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hc y hy.1 h hh)
  have hmon : Monotone (fun i => (N i).map q) :=
    fun _ _ hij => Subgroup.map_mono (hm hij)
  have hmem : ∀ z ∈ (L ⊓ H).map q, ∃ i, z ∈ (N i).map q := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hz
    obtain ⟨i, hi⟩ := hl y hy.1
    exact ⟨i, Subgroup.mem_map_of_mem q hi⟩
  obtain ⟨i, hi⟩ := fg_chain_bound hmon _ hz hmem
  apply coset_chain_bound hm L H hl (max i n)
  have hker : q.ker ≤ N (max i n) := by
    rw [show q.ker = N n from QuotientGroup.ker_mk' (N n)]
    exact hm (le_max_right i n)
  have hquot : (L ⊓ H).map q ≤ (N (max i n)).map q :=
    hi.trans (Subgroup.map_mono (hm (le_max_left i n)))
  rwa [Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq_self hker] at hquot

end K1798

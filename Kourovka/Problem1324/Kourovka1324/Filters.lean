import Kourovka1324.Base
open Filter Topology Set
namespace K1324
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

theorem exists_ultra {s : Set G} (h : ∃ᶠ x in 𝓝 (1 : G), x ∈ s) :
    ∃ p : Ultrafilter G, (p : Filter G) ≤ 𝓝 (1 : G) ∧ s ∈ p := by
  letI := frequently_mem_iff_neBot.mp h
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le (𝓝 (1 : G) ⊓ 𝓟 s)
  exact ⟨p, hp.trans inf_le_left, le_principal_iff.mp (hp.trans inf_le_right)⟩

theorem eventually_of_all {s : Set G}
    (h : ∀ p : Ultrafilter G, (p : Filter G) ≤ 𝓝 (1 : G) → s ∈ p) :
    s ∈ 𝓝 (1 : G) := by
  by_contra hn
  have hf : ∃ᶠ x in 𝓝 (1 : G), x ∈ sᶜ := by
    simpa [Filter.Frequently, Filter.Eventually] using hn
  obtain ⟨p,hp,hc⟩ := exists_ultra hf
  exact Ultrafilter.compl_mem_iff_notMem.mp hc (h p hp)

theorem few_subgroup (hf : Few G) (K : Subgroup G) : Few K := by
  apply Set.Finite.of_injOn (f := Ultrafilter.map ((↑) : K → G)) _ _ hf
  · intro p hp
    change Filter.map _ (p : Filter K) ≤ 𝓝 (1 : G)
    exact (Filter.map_mono hp).trans (continuous_subtype_val.tendsto (1 : K))
  · intro p _ q _ he
    apply Ultrafilter.coe_injective
    exact (Filter.map_inj (m := ((↑) : K → G)) Subtype.val_injective).mp
      (congrArg (fun v : Ultrafilter G => (v : Filter G)) he)
theorem few_colors (hf : Few G) {α : Type*} [Finite α] (c : G → α)
    (h : ∀ i, ∃ᶠ x in 𝓝 (1 : G), c x = i) :
    Nat.card α ≤ Nat.card {p : Ultrafilter G // (p : Filter G) ≤ 𝓝 (1 : G)} := by
  classical
  let P := {p : Ultrafilter G // (p : Filter G) ≤ 𝓝 (1 : G)}
  haveI : Finite P := Set.finite_coe_iff.mpr hf
  have H : ∀ i : α, ∃ p : P, {x | c x = i} ∈ p.val := by
    intro i
    obtain ⟨p,hp,hi⟩ := exists_ultra (s := {x | c x = i}) (h i)
    exact ⟨⟨p,hp⟩,hi⟩
  choose f hmem using H
  refine Nat.card_le_card_of_injective f ?_
  intro i j hij
  have hi := hmem i
  rw [hij] at hi
  obtain ⟨x, hxi, hxj⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (f := ((f j).val : Filter G)) hi (hmem j))
  exact Eq.trans (Eq.symm hxi) hxj

end K1324

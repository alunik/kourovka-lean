import Kourovka859.Avoid
import Kourovka859.Exhaust
import Kourovka859.Iso
import Kourovka859.Radical
import Kourovka859.Sep
import Kourovka859.Transfer

/-!
# Poletskikh and Protasov, Kourovka Notebook 8.59

Local nilpotence is a property of the underlying abstract group.
Only proper closed normal subgroups are assumed compact.
-/

set_option autoImplicit false
universe u
namespace Protasov

/-- Under the normal subgroup condition there is a compact open normal subgroup. -/
theorem kourovka_8_59 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (ln : ∀ H : Subgroup G, H.FG → Group.IsNilpotent H)
    (sm : ∀ H : Subgroup G, H.Normal → IsClosed (H : Set G) → H ≠ ⊤ → IsCompact (H : Set G)) :
    ∃ H : Subgroup G, H.Normal ∧ IsOpen (H : Set G) ∧ IsCompact (H : Set G) := by
  by_contra no
  have nf := no_finite sm no
  have rd := rad_dense ln sm no
  have ex := compactExhaust rd
  have pf := perf_of_exhaust sm no ex
  have sep := separates nf
  have iso := isolates pf rd sep
  have avoid := avoid_powers nf rd iso
  have once : ∀ C : Set G, Thin C → ∃ g, g ∉ C := by
    intro C hc
    obtain ⟨g,hg⟩ := avoid 1 C hc
    exact ⟨g, by simpa using hg 1 le_rfl le_rfl⟩
  obtain ⟨V,vo,vc,_⟩ := ex ∅ isCompact_empty
  obtain ⟨n,hn,N,hN,he⟩ := eng_compact ln rd V vc
  obtain ⟨U,uo,uc,hle⟩ := ex N hN.2
  have up : U ≠ ⊤ := fun e => no ⟨U,by rw [e]; infer_instance,uo,uc⟩
  have law := transfer once sep (dense_derived pf rd) vo uo hN hle he
  obtain ⟨K,_,C,hc,act⟩ := iso U uo up n hn
  obtain ⟨g,hg⟩ := avoid n C hc
  obtain ⟨k,_,hk,ht⟩ := act g hg
  exact eng_escape U g k hk n ht (law k g)

end Protasov

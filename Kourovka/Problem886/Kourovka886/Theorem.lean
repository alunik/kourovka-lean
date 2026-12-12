import Kourovka886.Action
import Kourovka886.Baire
import Kourovka886.Bound
import Kourovka886.Iso
import Kourovka886.Powers
import Kourovka886.Sep
import Kourovka886.Transfer

/-!
# Charin's question, Kourovka Notebook 8.86

The group is Hausdorff. Local nilpotence is imposed on the underlying
abstract group. No countability, periodicity or uniformity assumption is used.
-/

set_option autoImplicit false
universe u
namespace Charin

/-- Every noncompact locally compact locally nilpotent group all of whose
proper closed subgroups are compact is abelian. -/
theorem kourovka_8_86 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (ln : ∀ H : Subgroup G, H.FG → Group.IsNilpotent H)
    (sm : ∀ H : Subgroup G, IsClosed (H : Set G) → H ≠ ⊤ → IsCompact (H : Set G))
    (nc : ¬ IsCompact (Set.univ : Set G)) :
    ∀ x y : G, x * y = y * x := by
  by_contra na
  obtain ⟨ex,pf⟩ := reduction (G := G) ln sm nc na
  have rd := rad_dense ln sm nc ex pf
  have sep := separates sm nc
  have iso := isolates pf rd sep
  obtain ⟨V,vo,vc,_⟩ := ex ∅ isCompact_empty
  obtain ⟨n,hn,N,hN,he⟩ := eng_compact ln rd V vc
  obtain ⟨U,uo,uc,hle⟩ := ex N hN.2
  have law := transfer nc sep (dense_derived pf rd) vo uo hN hle he
  exact no_bound nc ex iso n (first_bound iso uo uc hn law)

end Charin

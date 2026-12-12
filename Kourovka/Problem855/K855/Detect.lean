import K855.Classes
import K855.DetectSlice
import K855.DetectTransfer

noncomputable section
namespace K855
universe u
open scoped Classical

variable {A B C D : QVar.{u}}

/-- Membership of every finitely generated extension gives membership of the full
wreath product. We use the projection restricted to a subgroup and then its kernel. -/
private theorem full_wreath_mem
    (rev : ∀ (G : Type u) [Group G] [Group.FG G], Ext A (SClass B D) G → C G)
    {X V : Type u} [Group X] [Group V] (hX : A X) (hV : SClass B D V) :
    C (X ≀ᵣ V) := by
  obtain ⟨Y, _, f, hf, hy⟩ := ext_wreath_aux (S := SClass B D) hX hV
  apply QVar.fg
  intro H hH
  apply rev
  let g := f.comp H.subtype
  refine ⟨Y, _, g, ?_, hy⟩
  let i := (H.subtype.comp g.ker.subtype).codRestrict f.ker (fun x => x.property)
  exact QVar.sub hf i (fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) e)))

theorem detect
    (split : ∃ (X : Type u) (_ : Group X), A X ∧ Group.FG X ∧
      ∀ (T : Type u) [Group T] [Nontrivial T], ∀ (M : Type u) [Group M],
        A M → ∀ f : M →* ↥(RestrictedWreath X T), ¬ Function.Surjective f)
    (fwd : ∀ (G : Type u) [Group G] [Group.FG G], C G → Ext A (SClass B D) G)
    (rev : ∀ (G : Type u) [Group G] [Group.FG G], Ext A (SClass B D) G → C G)
    {U : Type u} [Group U] [Group.FG U] (hU : Approx (SClass B D) U) :
    SClass B D U := by
  obtain ⟨X, _, hX, hfg, hs⟩ := split
  have hW : C ↥(RestrictedWreath X (U × U)) := by
    apply C.local_closed
    intro s
    obtain ⟨R, hR⟩ := RestrictedWreath.transfer s
    obtain ⟨V, _, hv, f, hf⟩ := approx_pair hU hU R
    exact ⟨X ≀ᵣ V, _, full_wreath_mem rev hX hv, hR V f hf⟩
  obtain ⟨Y, _, f, hf, hy⟩ := fwd _ hW
  obtain ⟨g, hg⟩ := RestrictedWreath.two_copy f (by
    intro T _ _ H hH
    exact hs T H (QVar.sub hf (Subgroup.inclusion hH) (Subgroup.inclusion_injective hH)))
  exact sclass_sub hy g hg

end K855

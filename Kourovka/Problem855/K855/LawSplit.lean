import K855.LawLift
import K855.LawRepeat
import K855.LawSelect

noncomputable section
namespace K855
universe u
open scoped Classical
open FreeGroup Word

/-- Every optimizing law fails in a restricted wreath product with any
nontrivial top. The finitely generated base can be fixed uniformly. -/
theorem split_law {A : QVar.{u}} {w : FreeGroup ℕ} (hw : w ≠ 1)
    (_h : Law A w) (he : weight w = grade A) :
    ∃ (X : Type u) (_ : Group X), A X ∧ Group.FG X ∧
      ∀ (T : Type u) [Group T] [Nontrivial T],
        ∃ g : ℕ → ↥(RestrictedWreath X T), lift g w ≠ 1 := by
  obtain ⟨P,_,ρ,hρ,hP⟩ := exact_qvar A
  let V := (Finset.range w.toWord.length).image ρ
  let U := Subgroup.closure (V : Set P)
  refine ⟨U,inferInstance,QVar.sg hP U,by unfold U; infer_instance,?_⟩
  intro T _ _
  by_cases hn : (w.toWord.map Prod.fst).Nodup
  · obtain ⟨x,hx⟩ := exists_ne (1 : T)
    obtain ⟨f,hf⟩ := lift_select_ne (fun e => hw (toWord_eq_nil_iff.mp e)) hn x hx
    rw [mk_toWord] at hf
    refine ⟨fun i => RestrictedWreath.top U T (f i),?_⟩
    rw [← lift_comp]
    intro e
    apply hf
    have h := congrArg (RestrictedWreath.proj U T) e
    simpa [RestrictedWreath.proj] using h
  · obtain ⟨g,hg⟩ := tagged_split (T := T) isReduced_toWord hn
    obtain ⟨hne,hlt⟩ := coded_shorter hw (g := g) (hg 1)
    refine realize (g := g) ρ ?_ U ?_
    · intro e
      exact (hlt.trans_eq he).not_ge (grade_le hne ((hρ _).mp e))
    · intro i hi
      exact Subgroup.subset_closure (Finset.mem_image_of_mem ρ (Finset.mem_range.mpr hi))

theorem splitting {A : QVar.{u}} (h : Small A) :
    ∃ (X : Type u) (_ : Group X), A X ∧ Group.FG X ∧
      ∀ (T : Type u) [Group T] [Nontrivial T],
        ∀ (M : Type u) [Group M], A M → ∀ f : M →* ↥(RestrictedWreath X T),
          ¬ Function.Surjective f := by
  obtain ⟨w,hw,hw',he⟩ := grade_spec h
  obtain ⟨X,_,hX,hf,k⟩ := split_law hw hw' he
  refine ⟨X,_,hX,hf,?_⟩
  intro T _ _ M _ hM f hs
  obtain ⟨g,hg⟩ := k T
  exact hg (law_map hw' hM f hs g)

end K855

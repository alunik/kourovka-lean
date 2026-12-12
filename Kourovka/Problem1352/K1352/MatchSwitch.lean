import K1352.MatchBalance
import K1352.Sub

namespace K1352.Forest
open Match

variable {I X : Type} {T : I → Theory}
variable (F : Forest T X)

/-- Every tree has a finite descendant-closed set containing it. -/
private theorem descendants (x : X) :
    ∃ s : Finset X, x ∈ s ∧ ∀ z ∈ s, ∀ y ∈ F.kids z, y ∈ s := by
  classical
  induction x using (measure F.ht).wf.induction with
  | h x ih =>
    have each : ∀ y, ∃ t : Finset X, y ∈ F.kids x →
        y ∈ t ∧ ∀ z ∈ t, ∀ a ∈ F.kids z, a ∈ t := by
      intro y
      by_cases hy : y ∈ F.kids x
      · obtain ⟨t,ht⟩ := ih y (F.lower hy)
        exact ⟨t,fun _ => ht⟩
      · exact ⟨∅, fun h => (hy h).elim⟩
    choose t ht using each
    refine ⟨insert x ((F.kids x).biUnion t), Finset.mem_insert_self ..,?_⟩
    intro z hz y hy
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨y,hy,(ht y hy).1⟩
    · obtain ⟨a,ha,ha'⟩ := Finset.mem_biUnion.mp hz
      exact ⟨a,ha,(ht a ha).2 z ha' y hy⟩

theorem unique_uncolored : ∃! u : F.Unary, F.root u.val = none := by
  have unary : F.supported (F.v 0) {0} ∧ ¬ F.ground (F.v 0) :=
    ⟨(F.var_support 0 _).mpr rfl, fun h => (F.var_support 0 ∅).mp h⟩
  refine ⟨⟨F.v 0,unary⟩, F.vroot 0, ?_⟩
  intro u hu
  obtain ⟨n,hn⟩ := F.isVar _ hu
  have supp := u.property.1
  rw [hn] at supp
  have hn' : n = 0 := (F.var_support _ _).mp supp
  exact Subtype.ext (hn.trans (congrArg F.v hn'))

/-- If β changes the root of a one-variable tree, the new tree must already
    occur below the image of that variable. Injectivity rules out projections
    onto images of the original children. -/
theorem finite_changes (β : X → X) (hβ : Endo F.m β)
    (hinj : Set.InjOn β {x | F.supported x {0}})
    (hkid : ∀ {x y s}, F.supported x s → y ∈ F.kids x → F.supported y s) :
    Finite (Change (fun u : F.Unary => F.root u.val) (fun u => F.root (β u.val))) := by
  classical
  obtain ⟨D,init,closed⟩ := F.descendants (β (F.v 0))
  have contain : ∀ z, F.supported z {0} → F.root z ≠ F.root (β z) → β z ∈ D := by
    intro z
    induction z using (measure F.ht).wf.induction with
    | h z ih =>
      intro hz hdiff
      cases hr : F.root z with
      | none =>
        obtain ⟨n,rfl⟩ := F.isVar _ hr
        have hn : n = 0 := (F.var_support n _).mp hz
        rw [hn]
        exact init
      | some i =>
        have hnew : F.root (β z) ≠ some i := fun e => hdiff (hr.trans e.symm)
        have hw : β z ∈ F.names i (β z) := by simp [names,hnew]
        obtain ⟨y,hy,hby⟩ := F.names_map hβ i z _ hw
        have child : y ∈ F.kids z := by simpa [names,hr] using hy
        have sy := hkid hz child
        by_cases e : F.root (β y) = some i
        · have diff : F.root y ≠ F.root (β y) := fun h => F.alien hr child (h.trans e)
          apply closed _ (ih y (F.lower child) sy diff)
          simpa [names,e] using hby
        · have eq : β z = β y := by simpa [names,e] using hby
          have zy := hinj hz sy eq
          exact (Nat.ne_of_lt (F.lower child) (congrArg F.ht zy.symm)).elim
  let C := Change (fun u : F.Unary => F.root u.val) (fun u => F.root (β u.val))
  let f : C → D := fun u => ⟨β u.val.val, contain _ u.val.property.1 u.property⟩
  apply Finite.of_injective f
  intro a b e
  exact Subtype.ext (Subtype.ext (hinj a.val.property.1 b.val.property.1
    (congrArg (fun z : D => z.val) e)))

end K1352.Forest

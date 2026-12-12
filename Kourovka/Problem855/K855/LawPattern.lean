import K855.LawSelect

noncomputable section
namespace K855.Word
universe u v
open scoped Classical
open FreeGroup

variable {P : Type u} [Group P]

theorem test_exists {g : ℕ → P} {w : FreeGroup ℕ} (hw : w ≠ 1) (h : lift g w = 1)
    (hn : ((tagged g 1 w.toWord).map Prod.fst).Nodup) :
    ∃ (a : ℕ) (b : Bool) (s t : Finset P), s.Nonempty ∧ Disjoint s t ∧
      ∀ (X : Type v) [Group X] (x : X),
        lift (test a g (cond b x x⁻¹)) w =
          ⟨fun z => if z ∈ s then x else if z ∈ t then x⁻¹ else 1, 1⟩ := by
  let L := tagged g 1 w.toWord
  have hL : L ≠ [] := by
    intro e
    have he : w.toWord.length = 0 := by
      unfold L at e
      rw [← tagged_length g 1 w.toWord, e, List.length_nil]
    exact hw (toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp he))
  obtain ⟨⟨⟨a,y⟩,d⟩,hy⟩ := List.exists_mem_of_ne_nil L hL
  let sites (b : Bool) := L.toFinset.preimage (fun z => ((a,z),b)) (by
    intro x _ y _ e
    exact congrArg (fun p => p.1.2) e)
  have em (z : P) (b : Bool) : z ∈ sites b ↔ ((a,z),b) ∈ tagged g 1 w.toWord := by
    exact Finset.mem_preimage.trans List.mem_toFinset
  by_cases hs : (sites true).Nonempty
  · refine ⟨a,true,sites true,sites false \ sites true,hs,?_,?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hp hn' => (Finset.mem_sdiff.mp hn').2 hp)
    intro X _ x
    apply RegularWreathProduct.ext
    · funext z
      rw [test_eval hn]
      by_cases hz : z ∈ sites true
      · simp [hz, (em z true).mp hz]
      · simp [hz, ← em]
    · exact (test_right _ _).trans h
  · have ht : (sites false).Nonempty := by
      cases d
      · exact ⟨y,(em y false).mpr hy⟩
      · exact (hs ⟨y,(em y true).mpr hy⟩).elim
    refine ⟨a,false,sites false,∅,ht,by simp,?_⟩
    intro X _ x
    apply RegularWreathProduct.ext
    · funext z
      rw [test_eval hn]
      have hz : z ∉ sites true := fun hz => hs ⟨z,hz⟩
      simp [← em, hz]
    · exact (test_right _ _).trans h

theorem test_surjects {g : ℕ → P} {w : FreeGroup ℕ} (hw : w ≠ 1) (h : lift g w = 1)
    (hn : ((tagged g 1 w.toWord).map Prod.fst).Nodup) (X : Type v) [Group X] :
    ∃ z : P, ∀ x : X, ∃ f : ℕ → X ≀ᵣ P, (lift f w).right = 1 ∧ (lift f w).left z = x := by
  obtain ⟨a,b,s,t,⟨z,hz⟩,_,e⟩ := test_exists.{u,v} hw h hn
  refine ⟨z,fun x => ⟨test a g (cond b x x⁻¹),?_⟩⟩
  rw [e]
  simp [hz]

theorem pattern_aux {D : QVar.{u}} {g : ℕ → P} (hP : D P) {w : FreeGroup ℕ}
    (hw : w ≠ 1) (h : Law D w) (hn : ((tagged g 1 w.toWord).map Prod.fst).Nodup) :
    Pattern D := by
  obtain ⟨a,b,s,t,hs,ht,e⟩ := test_exists.{u,u} hw (h P hP g) hn
  refine ⟨P,_,s,t,hP,hs,ht,?_⟩
  intro X _ x
  rw [← e X x, mem_res]
  intro Y _ hY f
  rw [lift_comp]
  exact h Y hY _

end K855.Word

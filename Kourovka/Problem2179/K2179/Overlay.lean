import K2179.Bridge
import K2179.Layers
import K2179.PowerMachine

/-! A finite set of possible signed exponents can label infinitely many disjoint
charts. Regularity of each level suffices for the whole variable family. -/
namespace K2179.Overlay
open K2179.Sep K2179.Transfer

variable {ι : Type} {V : ι → Code} {F : ι → Family} {G : Family}

def Contact (V : ι → Code) (x : Bits) := ∃ i u y, u ∈ V i ∧ x = front u y

noncomputable def route (V : ι → Code) (F : ι → Family) : Family := by
  classical
  exact fun q x =>
    if h : Contact V x then
      front h.choose_spec.choose (F h.choose q h.choose_spec.choose_spec.choose)
    else x

/-- Before a branch has been entered the only data needed are the current
left quotients of the finitely many languages. -/
theorem before (hi : ∀ i u, u ∈ V i → AtState G u u (F i))
    (ho : ∀ x, ¬Contact V x → ∀ q, G q x = x) (w : Word)
    (h : ¬ ∃ i u d, u ∈ V i ∧ w = u ++ d) :
    AtState G w w (route (fun i => Sep.residual (V i) w) F) := by
  classical
  intro q x
  let R := fun i => Sep.residual (V i) w
  change G q (front w x) = front w (route R F q x)
  by_cases hit : Contact R x
  · let i := hit.choose
    let u := hit.choose_spec.choose
    let y := hit.choose_spec.choose_spec.choose
    have e : w ++ u ∈ V i ∧ x = front u y := hit.choose_spec.choose_spec.choose_spec
    have t := hi i (w ++ u) e.1 q y
    rw [front_append, front_append] at t
    simp only [route, dite_eq_left hit]
    exact (congrArg (fun z => G q (front w z)) e.2).trans t
  · have off : ¬Contact V (front w x) := by
      rintro ⟨i,u,y,hu,he⟩
      rcases comparable w u x y he with ⟨d, hd⟩ | ⟨d, hd⟩
      · exact h ⟨i, u, d, hu, hd⟩
      · subst u
        rw [front_append] at he
        exact hit ⟨i, d, y, hu, front_inj w he⟩
    rw [ho _ off]
    simp only [route, dite_eq_right hit]

theorem assemble [Finite ι] (hv : ∀ i, Reg (V i)) (hf : ∀ i, Rational (F i))
    (hi : ∀ i u, u ∈ V i → AtState G u u (F i))
    (ho : ∀ x, ¬Contact V x → ∀ q, G q x = x) : Rational G := by
  classical
  have localG : Local G := by
    intro x hx q
    by_cases h : Contact V x
    · obtain ⟨i, u, y, hu, rfl⟩ := h
      have e := hi i u hu
      rw [e q _, e blank _, (hf i).locality y (fun k => hx (e.hit k)) q]
    · rw [ho x h, ho x h]
  choose A ha hA using fun i => (hf i).bounded
  let R := (i : ι) → ↥(Set.range (Sep.residual (V i)))
  have _fin (i : ι) : Finite ↥(Set.range (Sep.residual (V i))) := (hv i).to_subtype
  let f : R → Family := fun r => route (fun i => (r i).val) F
  refine Bounded.rational ?_ localG
  refine ⟨(⋃ i, A i) ∪ Set.range f, (Set.finite_iUnion ha).union (Set.finite_range f), ?_⟩
  intro w
  by_cases h : ∃ i u d, u ∈ V i ∧ w = u ++ d
  · obtain ⟨i, u, d, hu, rfl⟩ := h
    exact (hi i u hu).resolves ((hA i d).mono (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨i,hy⟩)))
  · exact Or.inr ⟨_, Or.inr ⟨fun i => ⟨Sep.residual (V i) w, w, rfl⟩, rfl⟩, w, before hi ho w h⟩

open K2179.Bridge

/-- The family on the union of the aligned cylinders is of the same kind
as the original family, even with infinitely many requests. -/
theorem readout {α : Type} [Finite ι] {d : α → Word} (sep : Insert.Sep d)
    (tag : α → ι) (reg : ∀ i, Reg {w | ∃ a, tag a = i ∧ w = d a})
    (T : ι → Insert.Pair → Insert.Pair) (ht : ∀ i, Admissible (T i)) :
    Admissible (Insert.store d (fun a => T (tag a))) := by
  refine ⟨Insert.store_family sep (fun a => (ht (tag a)).family), fun b => ?_⟩
  refine assemble reg (fun i => (ht i).rational b) ?_ ?_
  · rintro i _ ⟨a, rfl, rfl⟩ q x
    rw [front_eq, front_eq]
    exact Insert.pack_in sep (fun c => T (tag c) q) b a x
  · intro x hx q
    have no : ¬ Insert.Hit d x := by
      rintro ⟨a, y, hy⟩
      exact hx ⟨tag a, d a, y, ⟨a,rfl,rfl⟩, hy.trans (front_eq _ _).symm⟩
    exact Insert.pack_out no (fun a => T (tag a) q) b

#print axioms readout
end K2179.Overlay

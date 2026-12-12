import K1352.MatchDef
import K1352.MatchLocal

namespace K1352.Forest
open Match

variable {I X : Type} {T : I → Theory}
variable (F : Forest T X) (β : X → X)

/-- All colors except one admit perfect matchings respecting both heights.
    Balance is taken on the finite set of changes, even for infinite I. -/
theorem exists_matching (hβ : Endo F.m β)
    (hinj : Set.InjOn β {x | F.supported x {0}})
    (hroot : ∀ u : F.Unary, F.root (β u.val) ≠ none)
    (hkid : ∀ {x y s}, F.supported x s → y ∈ F.kids x → F.supported y s)
    (models : ∀ i, ∃ B : Type, Nontrivial B ∧ Finite B ∧ Nonempty (Model (T i) B)) :
    ∃ j, Nonempty (F.Matching β j) := by
  classical
  have : Finite (Change F.before (F.after β)) := F.finite_changes β hβ hinj hkid
  have each : ∀ i, ∃ m : F.Outgoing β i → F.Incoming β i, Function.Injective m ∧
      ∀ q, F.ht (m q).val.val < F.ht q.val.val ∧
        F.ht (β q.val.val) < F.ht (β (m q).val.val) := by
    intro i
    obtain ⟨B,hB,fB,⟨M⟩⟩ := models i
    exact F.match_color β hβ hinj hkid i M
  choose m hm using each
  obtain ⟨j,_,onto⟩ := balance F.before (F.after β) F.unique_uncolored hroot m
    (fun i => (hm i).1)
  let e (i : I) (h : i ≠ j) : F.Outgoing β i ≃ F.Incoming β i :=
    Equiv.ofBijective (m i) ⟨(hm i).1,onto i h⟩
  let Q (i : I) (u : F.Unary) := F.before u = some i ∧ F.after β u ≠ some i
  let P (i : I) (u : F.Unary) := F.before u ≠ some i ∧ F.after β u = some i
  let s (i : I) (u : F.Unary) :=
    if hij : i ≠ j then
      if hq : Q i u then (e i hij ⟨u,hq⟩).val
      else if hp : P i u then ((e i hij).symm ⟨u,hp⟩).val
      else u
    else u
  have fwd (i) (hij : i ≠ j) (q : F.Outgoing β i) : s i q.val = (e i hij q).val := by
    have hq : Q i q.val := q.property
    simp only [s,dite_eq_left hij,dite_eq_left hq]
  have bwd (i) (hij : i ≠ j) (p : F.Incoming β i) : s i p.val = ((e i hij).symm p).val := by
    have hq : ¬ Q i p.val := fun h => p.property.1 h.1
    have hp : P i p.val := p.property
    simp only [s,dite_eq_left hij,dite_eq_right hq,dite_eq_left hp]
  refine ⟨j,⟨⟨s,?_,?_,?_⟩⟩⟩
  · intro i u
    by_cases hij : i ≠ j
    · by_cases hq : Q i u
      · let q : F.Outgoing β i := ⟨u,hq⟩
        change s i (s i q.val) = q.val
        rw [fwd i hij q,bwd i hij,Equiv.symm_apply_apply]
      by_cases hp : P i u
      · let p : F.Incoming β i := ⟨u,hp⟩
        change s i (s i p.val) = p.val
        rw [bwd i hij p,fwd i hij,Equiv.apply_symm_apply]
      · have fix : s i u = u := by simp [s,hij,hq,hp]
        rw [fix,fix]
    · simp only [s,dite_eq_right hij]
  · intro i hij u h₁ h₂
    let q : F.Outgoing β i := ⟨u,h₁,h₂⟩
    have sq : s i u = (e i hij q).val := fwd i hij q
    rw [sq]
    exact ⟨(e i hij q).property.1,(e i hij q).property.2,((hm i).2 q).1⟩
  · intro i hij u h₁ h₂
    let p : F.Incoming β i := ⟨u,h₁,h₂⟩
    let q := (e i hij).symm p
    have sp : s i u = q.val := bwd i hij p
    have eq : m i q = p := (e i hij).apply_symm_apply p
    have lt := ((hm i).2 q).2
    rw [eq] at lt
    rw [sp]
    exact ⟨q.property.1,q.property.2,lt⟩

end K1352.Forest

import K855.LawTrace
import K855.Classes

noncomputable section
namespace K855.Word
universe u v
open scoped Classical
open FreeGroup

/-- The product of one counterexample for each failed law suffices. -/
theorem exact_exists (A : Cls.{u}) :
    ∃ (P : Type u) (_ : Group P) (g : ℕ → P),
      Exact A g ∧ (∀ (D : QVar.{u}), A = D.holds → D P) := by
  let I := ULift.{u} {w : FreeGroup ℕ // ¬ Law A w}
  have fail (i : I) : ∃ (G : Type u) (_ : Group G) (f : ℕ → G), A G ∧ lift f i.down.1 ≠ 1 := by
    have h := i.down.2
    unfold Law at h
    push Not at h
    obtain ⟨G,s,hG,f,hf⟩ := h
    exact ⟨G,s,f,hG,hf⟩
  choose G s f hf using fail
  let g : ℕ → ((i : I) → G i) := fun n i => f i n
  have ev (w : FreeGroup ℕ) (i : I) : lift g w i = lift (f i) w :=
    lift_comp (Pi.evalMonoidHom G i) g w
  refine ⟨(i : I) → G i, inferInstance, g, ?_, ?_⟩
  · intro w
    constructor
    · intro h
      by_contra h'
      let i : I := ⟨⟨w,h'⟩⟩
      exact (hf i).2 ((ev w i).symm.trans (congrFun h i))
    · intro h
      exact funext (fun i => (ev w i).trans (h (G i) (hf i).1 (f i)))
  · intro D e
    apply QVar.pi
    intro i
    rw [← e]
    exact (hf i).1

theorem exact_qvar (D : QVar.{u}) :
    ∃ (P : Type u) (_ : Group P) (g : ℕ → P), Exact D g ∧ D P := by
  obtain ⟨P,hP,g,hg,h⟩ := exact_exists D
  exact ⟨P,hP,g,hg,h D rfl⟩

variable {X : Type v} [Group X] {α : Type u} [DecidableEq α]

theorem lift_select_zero (l : List (α × Bool)) (a : α) (x : X) (ha : a ∉ l.map Prod.fst) :
    lift (fun i => if i = a then x else 1) (mk l) = 1 := by
  induction l with
  | nil => simp [lift_mk]
  | cons c l ih =>
    rcases c with ⟨y,b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    specialize ih ha.2
    cases b <;> simpa [lift_mk, Ne.symm ha.1] using ih

theorem lift_select (l : List (α × Bool)) (a : α) (x : X)
    (hn : (l.map Prod.fst).Nodup) :
    lift (fun i => if i = a then x else 1) (mk l) =
      if (a,true) ∈ l then x else if (a,false) ∈ l then x⁻¹ else 1 := by
  induction l with
  | nil => simp [lift_mk]
  | cons c l ih =>
    rcases c with ⟨y,b⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hy : y = a
    · subst y
      have ha : a ∉ l.map Prod.fst := hn.1
      have hz := lift_select_zero l a x ha
      have ht : (a,true) ∉ l := fun h => ha (List.mem_map_of_mem h)
      cases b <;> simp [lift_mk, ht] at hz ⊢ <;> simp [hz]
    · specialize ih hn.2
      cases b <;> simpa [lift_mk, hy, Ne.symm hy] using ih

theorem lift_select_ne {l : List (α × Bool)} (h : l ≠ []) (hn : (l.map Prod.fst).Nodup)
    (x : X) (hx : x ≠ 1) : ∃ f : α → X, lift f (mk l) ≠ 1 := by
  obtain ⟨⟨a,b⟩,h⟩ := List.exists_mem_of_ne_nil l h
  refine ⟨fun i => if i = a then x else 1, ?_⟩
  rw [lift_select l a x hn]
  cases b <;> simp [h,hx]
  split <;> simp [hx]

variable {P : Type u} [Group P]

def test (a : ℕ) (g : ℕ → P) (x : X) (j : ℕ) : X ≀ᵣ P :=
  ⟨fun k => if (j = a ∧ k = 1) then x else 1, g j⟩

theorem test_eval {g : ℕ → P} {w : FreeGroup ℕ}
    (hn : ((tagged g 1 w.toWord).map Prod.fst).Nodup) (a : ℕ) (z : P) (x : X) :
    (lift (test a g x) w).left z =
      if ((a,z),true) ∈ tagged g 1 w.toWord then x
      else if ((a,z),false) ∈ tagged g 1 w.toWord then x⁻¹ else 1 := by
  have h := tagged_eval (fun j k => if j = a ∧ k = 1 then x else 1) g 1 z w.toWord
  rw [mk_toWord, inv_one, one_mul] at h
  refine h.trans ?_
  rw [← lift_select _ _ x hn]
  apply congrArg (fun F : ℕ × P → X => lift F (mk (tagged g 1 w.toWord)))
  funext p
  rcases p with ⟨j,s⟩
  simp [inv_mul_eq_one]

theorem test_right {g : ℕ → P} {w : FreeGroup ℕ} (a : ℕ) (x : X) :
    (lift (test a g x) w).right = lift g w :=
  lift_right (fun j k => if j = a ∧ k = 1 then x else 1) g w

end K855.Word

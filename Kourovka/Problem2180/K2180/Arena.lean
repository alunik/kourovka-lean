import K2180.Profiles
import K2180.Register

/-! Stages with a single infinite class of available sites. A more
complicated child is restricted to one recurrent class after each step.
The profile on that class can still be chosen by any finite window. -/
namespace K2180
open History Local Set Recursion
open K2179.Recurrence K2179.LocalRules
open K2179.Localized (Site chart I₀)
noncomputable section

namespace Arena
variable {A : Base.Alphabet} {C : Sites} {α : Type}

def source (A : Base.Alphabet) (s : Tuple A.d) := Function.update s (Base.extra A) 1

structure Model (A : Base.Alphabet) where
  s : Tuple A.d
  π : ℝ → ℝ
  grid : ∀ p x, π (chart p x) = chart p (π x)
  static : ∃ p : Lift (Base.tuple A 1) (source A s), p.π = π
  rules : ∀ i, Law (s i)

namespace Model

theorem above_base (m : Model A) : Base.Over A m.s m.π := by
  obtain ⟨p,hp⟩ := m.static
  rw [← hp]
  refine ⟨p.onto,p.mono,?_⟩
  intro i hi x
  simpa only [source,Function.update_of_ne hi] using p.letters i x

def start (A : Base.Alphabet) : Model A where
  s := Base.tuple A 1
  π := id
  grid _ _ := rfl
  static := by
    have e : source A (Base.tuple A 1) = Base.tuple A 1 := by
      funext i
      by_cases h : i = Base.extra A
      · subst i; simp [source,Base.aux]
      simp [source,h]
    rw [e]
    exact ⟨⟨⟨id,Function.surjective_id,monotone_id,fun _ _ => rfl⟩,fun _ _ _ _ h => h⟩,rfl⟩
  rules := initial A

def patch (m : Model A) (a : Line) (ha : Law a) : Model A where
  s := Function.update m.s (Base.extra A) a
  π := m.π
  grid := m.grid
  static := by
    have e : source A (Function.update m.s (Base.extra A) a) = source A m.s := by
      funext i
      by_cases h : i = Base.extra A <;> simp [source,h]
    rw [e]
    exact m.static
  rules i := by
    by_cases h : i = Base.extra A
    · subst i; simpa using ha
    simpa [h] using m.rules i

def lift (m : Model A) (L : Cover) (t : Tuple A.d) (ht : L.Marks m.s t) : Model A where
  s := t
  π := m.π ∘ L.π
  grid p x := (congrArg m.π (L.proj (pose_map L p) x)).trans (m.grid p (L.π x))
  rules i := Cover.rules (f := m.s i) (f' := t i) (ht i) (m.rules i)
  static := by
    obtain ⟨p,hp⟩ := m.static
    have hs : L.Marks (source A m.s) (source A t) := by
      intro i
      by_cases h : i = Base.extra A
      · subst i
        simp only [source,Function.update_self]
        exact L.unit
      simp only [source,Function.update_of_ne h]
      exact ht _
    let q := hs.lift
    refine ⟨⟨⟨p.π ∘ q.π,p.onto.comp q.onto,p.mono.comp q.mono,?_⟩,?_⟩,?_⟩
    · intro i x
      exact (congrArg p.π (q.letters i x)).trans (p.letters i (q.π x))
    · intro w v U hU e
      exact q.germs w v _ (hU.preimage (p.mono.continuous_of_surjective p.onto)) (p.germs _ _ _ hU e)
    · change p.π ∘ q.π = _
      rw [hp]; rfl

end Model

/-- Input and output patterns are in site coordinates. The access word
preserves the single large interval of each site in the same chart. -/
structure State (A : Base.Alphabet) (C : Sites) (α : Type) where
  m : Model A
  a : Pattern α
  b : Pattern α
  port : Chart
  macro_range : range port = m.π ⁻¹' Ioo 0 1
  value : C.T → Line
  regular : Regular (C := C) value
  carries : Ports.Carries (Pattern.ports C a b) (m.s (Base.extra A)) value

namespace State

def read (z : State A C α) (w : Word A.d) : Prop :=
  ∀ p : C.T, ∀ x, eval z.m.s w (chart p (z.port x)) = chart p (z.port (z.value p x))

def change (z : State A C α) (v : C.T → Line) (hv : Regular (C := C) v) : State A C α where
  m := z.m.patch (Ports.modify (Pattern.ports C z.a z.b) (z.m.s (Base.extra A)) z.value v)
    (z.a.change_law z.b (z.m.rules _) z.regular hv)
  a := z.a
  b := z.b
  port := z.port
  macro_range := z.macro_range
  value := v
  regular := hv
  carries := by
    simp only [Model.patch,Function.update_self]
    exact z.carries.changed v

structure Above (L : Cover) (z y : State A C α) : Prop where
  marks : L.Marks z.m.s y.m.s
  denom : y.m.π = z.m.π ∘ L.π
  input : ∀ i, L.maps (z.a.c i) (y.a.c i)
  output : ∀ i, L.maps (z.b.c i) (y.b.c i)
  macro_map : L.maps z.port y.port
  profile : ∀ p, L.maps (z.value p) (y.value p)

theorem Above.read {L : Cover} {z y : State A C α} (e : Above L z y)
    {w : Word A.d} (h : z.read w) : y.read w := by
  intro p x
  have hm := L.comp (pose_map L p) e.macro_map
  exact Enlargement.agree (L.comp (e.marks.eval_map w) hm) (L.comp hm (e.profile p)) (h p) x

def reserve (z : State A C α) [Countable α] : Register where
  charts := insert z.port (range z.a.c ∪ range z.b.c)
  lines := range z.m.s ∪ range z.value
  small := ((countable_range _).union (countable_range _)).insert _
  few := (countable_range _).union (countable_range _)

end State


theorem inside_up {L : Cover} {b : ℝ} (h : L.π b ∈ I₀) : b ∈ I₀ := by
  have h₁ : L.π (-2) = -2 := by convert L.half (-4) using 1 <;> norm_num
  have h₂ : L.π 2 = 2 := by convert L.half 4 using 1 <;> norm_num
  exact ⟨lt_of_not_ge (fun hb => h.1.not_ge ((L.mono hb).trans_eq h₁)),
    lt_of_not_ge (fun hb => h.2.not_ge (h₂.symm.trans_le (L.mono hb)))⟩

def raised {L : Cover} {a : Pattern α} {c : α → Chart}
    (e : ∀ i, L.maps (a.c i) (c i)) : Pattern α where
  c := c
  sep := Enlargement.sep e a.sep
  inside i x := inside_up (L := L) (b := c i x) (by rw [L.proj (e i)]; exact a.inside _ _)

theorem State.enlarge [Countable α] (z : State A C α) (L : Cover)
    (h : z.reserve.Lifted L) : ∃ y : State A C α, State.Above L z y := by
  choose t ht using fun i => h.2 (z.m.s i) (Or.inl ⟨i,rfl⟩)
  choose v hv using fun p => h.2 (z.value p) (Or.inr ⟨p,rfl⟩)
  have marks : L.Marks z.m.s t := ht
  obtain ⟨ch,hch⟩ := h.1 z.port (mem_insert _ _)
  choose j ej using fun i => h.1 (z.a.c i) (mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
  choose k ek using fun i => h.1 (z.b.c i) (mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))
  let a := raised (L := L) (a := z.a) ej
  let b := raised (L := L) (a := z.b) ek
  have hc : range ch = (z.m.π ∘ L.π) ⁻¹' Ioo 0 1 := by
    ext x
    rw [Enlargement.full hch,z.macro_range]
    rfl
  have hr : Regular (C := C) v := by
    obtain ⟨r,e⟩ := z.regular
    refine ⟨r,?_⟩
    intro p q hq
    have t₁ := hv p
    rw [e p q hq] at t₁
    exact DFunLike.ext _ _ (congrFun (L.unique t₁ (hv q)))
  have hCarries : Ports.Carries (Pattern.ports C a b) (t (Base.extra A)) v :=
    marks.carries (Base.extra A) (B := Pattern.ports C z.a z.b)
      (fun i => by have e := L.comp (pose_map L i.1) (ej i.2); exact e)
      (fun i => by have e := L.comp (pose_map L i.1) (ek i.2); exact e)
      (fun _ => rfl) hv z.carries
  exact ⟨⟨z.m.lift L t marks,a,b,ch,hc,v,hr,hCarries⟩,marks,rfl,ej,ek,hch,hv⟩

/-- A family closed under arbitrary local choices, together with enough
lifts to include any requested countable list of further arrows. -/
structure Stage (A : Base.Alphabet) where
  C : Sites
  α : Type
  small : Countable α
  access : Word A.d
  states : Set (State A C α)
  live : states.Nonempty
  reads : ∀ z ∈ states, z.read access
  choose : ∀ z ∈ states, ∀ (v : C.T → Line) (e : Regular (C := C) v), z.change v e ∈ states
  lifts : ∀ z ∈ states, ∃ G : Register, ∀ L : Cover, G.Lifted L →
    ∃ y ∈ states, State.Above L z y

namespace Stage

def tuples (B : Stage A) := (fun z : State A B.C B.α => z.m.s) '' B.states

theorem marked (B : Stage A) (s : Tuple A.d) (hs : s ∈ B.tuples) :
    s (Base.ref A) ≠ 1 := by
  obtain ⟨z,_,rfl⟩ := hs
  exact Base.over_marked A z.m.above_base

def locationsAt (A : Base.Alphabet) : Sites where
  T := locations ternary (label A.r (0,true))
  nonempty := ⟨(0,true),rfl⟩
  radius := A.r
  rule := by
    intro p q e
    change (_ = label A.r (0,true)) ↔ (_ = label A.r (0,true))
    rw [e]
  sep := separated_atom A.spaced _

def startPattern : Pattern Unit where
  c _ := Chart.interval 0 1 zero_lt_one
  sep := fun _ _ _ _ _ => Subsingleton.elim _ _
  inside _ x := by
    obtain ⟨a,b⟩ := Chart.interval_mem 0 1 zero_lt_one x
    exact ⟨lt_trans (by norm_num : (-2 : ℝ) < 0) a,lt_trans b (by norm_num : (1:ℝ) < 2)⟩

def beginAt (A : Base.Alphabet) : State A (locationsAt A) Unit where
  m := Model.start A
  a := startPattern
  b := startPattern
  port := Chart.interval 0 1 zero_lt_one
  macro_range := Chart.interval_range _ _ _
  value _ := 1
  regular := Regular.const _
  carries := by
    intro i x
    simp only [Model.start,Base.aux]
    rfl

def beginSet (A : Base.Alphabet) := {z : State A (locationsAt A) Unit |
  z.a.c () = z.port ∧ z.b.c () = z.port}

def init (A : Base.Alphabet) : Stage A where
  C := locationsAt A
  α := Unit
  small := inferInstance
  access := [(Base.extra A,true)]
  states := beginSet A
  live := ⟨beginAt A,rfl,rfl⟩
  reads := by
    intro z hz p x
    obtain ⟨ha,hb⟩ := hz
    have h := z.carries (p,()) x
    change z.m.s _ (chart p (z.a.c () x)) = chart p (z.b.c () (z.value p x)) at h
    rw [ha,hb] at h
    simpa only [eval,FreeGroup.lift_mk,Bool.cond_true,List.map_singleton,List.prod_singleton] using h
  choose := fun _ hz _ _ => hz
  lifts := by
    intro z hz
    refine ⟨z.reserve,?_⟩
    intro L hL
    obtain ⟨y,hy⟩ := z.enlarge L hL
    refine ⟨y,?_,hy⟩
    obtain ⟨ha,hb⟩ := hz
    have i := hy.input ()
    have o := hy.output ()
    rw [ha] at i
    rw [hb] at o
    have ext {a b : Chart} (e : a.fn = b.fn) : a = b := by
      cases a; cases b; cases e; rfl
    exact ⟨ext (L.unique i hy.macro_map),ext (L.unique o hy.macro_map)⟩

end Stage


open Assembly
def atlas (A : Base.Alphabet) : Atlas A where
  places := range (Stage.tuples (A := A))
  init := ⟨(Stage.init A).tuples,⟨_,rfl⟩,Stage.beginAt A,⟨rfl,rfl⟩,rfl⟩
  inhabited := by
    rintro _ ⟨B,rfl⟩
    obtain ⟨z,hz⟩ := B.live
    exact ⟨_,z,hz,rfl⟩
  descends := by
    rintro _ ⟨B,rfl⟩ _ ⟨z,hz,rfl⟩
    exact ⟨_,z.m.above_base⟩

def Install (A : Base.Alphabet) : Prop :=
  ∀ (B : Stage A) (z : State A B.C B.α), z ∈ B.states →
    ∀ w : Word A.d, (∃ H : ℝ, 0 < H ∧ K2179.Barriers.Witnesses (signed z.m.s) w H) →
        ∃ D : Stage A, Nonempty (Placement B.tuples D.tuples (Base.ref A) w)

theorem answer (doStep : Install A) : Question := by
  apply Assembly.answer_of_placement A (atlas A)
  rintro _ ⟨B,rfl⟩ w _ ⟨z,hz,rfl⟩ hm
  obtain ⟨D,t⟩ := doStep B z hz w (Local.recurring z.m.rules w hm)
  exact ⟨_,⟨D,rfl⟩,t⟩

#print axioms Stage.init
#print axioms answer
end Arena
end
end K2180

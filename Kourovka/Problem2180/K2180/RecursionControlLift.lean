import K2180.RecursionControl

/-! Propagation of a common physical controller through arbitrary lifts. -/
namespace K2180.Recursion.Child.Control
open Local Arena Set
noncomputable section

variable {A : Base.Alphabet} {U C : Sites} {α κ : Type} {z z' : State A C α}
    {s : U.T ⊆ C.T} {w u v k : Word A.d} {L : Cover}

structure Above (D : Control z s κ w u v k) (D' : Control z' s κ w u v k)
    (L : Cover) : Prop where
  normal : Normal.Above D.B D'.B L
  data : ∀ i, Record.Lift (D.a i) (D'.a i) L.toEnlargement
  target : L.maps D.Y D'.Y

variable {D : Control z s κ w u v k} {D' : Control z' s κ w u v k}

theorem Above.position_map (h : D.Above D' L) (p : U.T) :
    L.maps (position U D.Y p) (position U D'.Y p) := by
  have e := L.comp (pose_map L p) h.target
  exact e

theorem Above.c (h : D.Above D' L) (j : κ) : L.maps (D.f.c j) (D'.f.c j) := by
  obtain ⟨p,hp⟩ := U.nonempty
  have e := (h.data ⟨p,hp⟩).target j
  rw [D.common,D'.common] at e
  exact e

theorem Above.slots (h : D.Above D' L) (j : Term) :
    L.maps (D.f.t j) (D'.f.t j) := by
  obtain ⟨p,hp⟩ := U.nonempty
  have e := (h.data ⟨p,hp⟩).slots j
  rw [D.common,D'.common] at e
  exact e

theorem frame_ext {f g : Frame κ Term} (e : f.E = g.E) (t : f.t = g.t) (s : f.S = g.S)
    (b : f.b = g.b) (c : f.c = g.c) : f = g := by
  cases f
  cases g
  dsimp only at e t s b c
  cases e
  cases t
  cases s
  cases b
  cases c
  rfl

theorem same_frame {a a' b b' : Record κ Term} {M : Enlargement}
    (ha : Record.Lift a a' M) (hb : Record.Lift b b' M) (eq : a.f = b.f) :
    a'.f = b'.f := by
  apply frame_ext
  · funext i
    have e := ha.calls i
    rw [eq] at e
    exact Enlargement.chart_eq e (hb.calls i)
  · funext j
    have e := ha.slots j
    rw [eq] at e
    exact Enlargement.chart_eq e (hb.slots j)
  · have e := ha.shift
    rw [eq] at e
    exact DFunLike.ext _ _ (congrFun (M.unique e hb.shift))
  · have e := ha.band
    rw [eq] at e
    exact Enlargement.chart_eq e hb.band
  · funext i
    have e := ha.target i
    rw [eq] at e
    exact Enlargement.chart_eq e (hb.target i)

variable (D)

def reserve [Countable κ] : Register := combine D.B.reserve
  ⟨insert D.Y (⋃ i, (D.a i).charts),⋃ i, (D.a i).lines,
    (countable_iUnion fun i => (D.a i).charts_small).insert _,
    countable_iUnion fun i => (D.a i).lines_small⟩

theorem moved {B' : Normal z' s (ℕ × κ)} (n : Normal.Above D.B B' L)
    {a' : U.T → Record κ Term} (ha : ∀ i, Record.Lift (D.a i) (a' i) L.toEnlargement)
    {Y' : Chart} (hy : L.maps D.Y Y') :
    ∃ D' : Control z' s κ w u v k, D'.B = B' ∧ D'.a = a' ∧ D'.Y = Y' ∧ D.Above D' L := by
  obtain ⟨p,hp⟩ := U.nonempty
  let j : U.T := ⟨p,hp⟩
  have common (i : U.T) : (a' i).f = (a' j).f :=
    same_frame (ha i) (ha j) ((D.common i).trans (D.common j).symm)
  have reg : Regular (C := U) (fun i => (a' i).p) := by
    obtain ⟨m,h⟩ := D.regular
    refine ⟨m,?_⟩
    intro i k he
    funext t
    have e := (ha i).entries t
    rw [show (D.a i).p = (D.a k).p from h i k he] at e
    exact DFunLike.ext _ _ (congrFun (L.unique e ((ha k).entries t)))
  have target (i : U.T) : L.maps (position U D.Y i) (position U Y' i) := by
    have e := L.comp (pose_map L i) hy
    exact e
  have ctl := D.ctrl.lift n.input n.output target ha (n.old.marks.eval_map w)
    (n.old.marks.eval_map u) (n.old.marks.eval_map k) (L.germ (n.old.marks.eval_map u) L.unit)
  exact ⟨⟨B',Y',(a' j).f,a',common,D.track.enlarge n ha,reg,ctl⟩,rfl,rfl,rfl,⟨n,ha,hy⟩⟩

theorem enlarge [Countable κ] (e : State.Above L z z') (h : D.reserve.Lifted L) :
    ∃ D' : Control z' s κ w u v k, D.Above D' L := by
  obtain ⟨hb,hk⟩ := combined h
  obtain ⟨B',n⟩ := D.B.enlarge e hb
  obtain ⟨Y',hy⟩ := hk.1 D.Y (mem_insert _ _)
  choose a' ha using fun i => (D.a i).raise L.toEnlargement
    (fun c hc => hk.1 c (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hc⟩)))
    (fun f hf => hk.2 f (mem_iUnion.mpr ⟨i,hf⟩))
  obtain ⟨D',_,_,_,h'⟩ := D.moved n ha hy
  exact ⟨D',h'⟩

#print axioms enlarge
end
end K2180.Recursion.Child.Control

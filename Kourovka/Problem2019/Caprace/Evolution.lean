import Caprace.Expansion
import Caprace.Decorations
import Caprace.Forest
import Caprace.Tower
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

/-!
# A distinguished block through a chain of decorations

The exterior lists only use letters below the current height. Their entry
and exit requirements can therefore be read before exposing the next level.
-/

namespace Caprace.Schreier

open ExcTree

variable {n : ℕ} {s t : Bool}

/-- A contiguous block of one type, with the lower-height letters on either side. -/
structure Marked (n : ℕ) where
  tag : Bool
  front : Tape n
  core : Block n tag
  back : Tape n

def Marked.tape (M : Marked n) : Tape n := M.front ++ (embed M.core ++ M.back)

namespace Data

variable {D D' : Data n} {i j k v : State n}
  {g : Gen n} {p q : Option (Letter n s)}
  {l l' : Tape n} {u u' : Block n s} {m : ℕ}

theorem Edge.det_back {z : Gen n × Bool} (h : D.Edge s i z k p) (h' : D.Edge s j z k q) :
    i = j ∧ p = q := by
  unfold Edge at h h'
  split at h
  · next ht => rw [ite_eq_left ht] at h'; exact h.det_back h'
  · next ht => rw [ite_eq_right ht] at h'; exact h.det h'

theorem Walk.det_back (h : D.Walk s i l k u) (h' : D.Walk s j l k u') :
    i = j ∧ u = u' := by
  induction l generalizing i j u u' with
  | nil => cases h; cases h'; exact ⟨rfl,rfl⟩
  | cons z l ih =>
    obtain ⟨_,_,_,e,w,rfl⟩ := cons_iff.mp h
    obtain ⟨_,_,_,e',w',rfl⟩ := cons_iff.mp h'
    obtain ⟨rfl,rfl⟩ := ih w w'
    obtain ⟨rfl,rfl⟩ := e.det_back e'
    exact ⟨rfl,rfl⟩

theorem Walk.split (h : D.Walk s i (l ++ l') k u) :
    ∃ j x y, D.Walk s i l j x ∧ D.Walk s j l' k y ∧ u = x ++ y := by
  induction l generalizing i u with
  | nil => exact ⟨i,[],u,.nil _,h,rfl⟩
  | cons z l ih =>
    obtain ⟨j,o,w,e,hw,rfl⟩ := cons_iff.mp h
    obtain ⟨k',x,y,hx,hy,rfl⟩ := ih hw
    exact ⟨k',_,y,.cons e hx,hy,(List.append_assoc _ _ _).symm⟩

theorem Walk.pure_length {q : Block n t} (h : D.Walk s i (embed q) k u) :
    u.length = q.length := by
  induction q generalizing i u with
  | nil => cases h; rfl
  | cons z q ih =>
    rcases z with ⟨y,r⟩
    obtain ⟨j,o,w,e,hw,rfl⟩ := Walk.cons_iff.mp h
    have ho : o ≠ none := by
      intro he
      subst o
      unfold Edge at e
      split at e <;> cases e
    cases o with
    | none => contradiction
    | some x => simp [mark,ih hw]

variable {t₀ : ExcTree} {ts rs : List ExcTree} {M M' : Marked n} {p₀ : Decor}

/-- The parse of one node exposes a closed walk and its nonempty block. -/
theorem Parse.node_iff :
    D.Parse [.node s ts] l ↔
    ∃ (v : Tape n) (q : Block n s), D.Parse ts v ∧ D.Walk s 0 v 0 q ∧
      FreeGroup.IsReduced v ∧ FreeGroup.IsReduced q ∧ q ≠ [] ∧
      FreeGroup.IsReduced (ExcTree.node s ts).word ∧ l = embed q := by
  constructor
  · intro h
    cases h with
    | node child read int red ne lit tail =>
      cases tail
      exact ⟨_,_,child,read,int,red,ne,lit,List.append_nil _⟩
  · rintro ⟨_,_,child,read,int,red,ne,lit,rfl⟩
    simpa using Parse.node child read int red ne lit Parse.nil

theorem Parse.small_single (h : D.Parse [t₀] l) :
    Small m l ↔ t₀.height ≤ m := by simpa using h.small_iff (m := m)

/-- The marked block contains all letters of maximum height. -/
structure Valid (D : Data n) (t : ExcTree) (M : Marked n) : Prop where
  parse : D.Parse [t] M.tape
  red : FreeGroup.IsReduced M.core
  ne : M.core ≠ []
  front : Small (t.height - 1) M.front
  back : Small (t.height - 1) M.back

theorem Valid.bound (h : D.Valid t₀ M) (b : ℕ) :
    Small b M.tape ↔ t₀.height ≤ b := h.parse.small_single

theorem Valid.core_bound (h : D.Valid t₀ M) :
    ∀ y ∈ M.core, y.1.height ≤ t₀.height := by
  have hm := (h.bound _).mpr le_rfl
  rw [Marked.tape, Small.append, Small.append, Small.embedded] at hm
  exact hm.2.1

theorem Valid.core_height (h : D.Valid t₀ M) (ht : 0 < t₀.height) :
    ∃ y ∈ M.core, y.1.height = t₀.height := by
  by_contra! hn
  have hm : Small (t₀.height-1) M.tape := by
    rw [Marked.tape, Small.append, Small.append, Small.embedded]
    refine ⟨h.front, ?_, h.back⟩
    intro y hy
    have := h.core_bound y hy
    have := hn y hy
    omega
  have := (h.bound _).mp hm
  omega

theorem Valid.length_le (h : D.Valid t₀ M) : M.core.length ≤ t₀.bCount := by
  have := h.parse.length_le
  simp [Marked.tape, embed] at this
  omega

theorem Valid.agree (h : D.Valid t₀ M) (he : D.Agrees D' m) (ht : t₀.height ≤ m) :
    D'.Valid t₀ M :=
  ⟨h.parse.agree he (by simpa),h.red,h.ne,h.front,h.back⟩

theorem Success.seed (h : D.Success (.node s ts)) :
    ∃ q : Block n s, D.Valid (.node s ts) ⟨s,[],q,[]⟩ := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨v,q,child,read,int,red,ne,lit,rfl⟩ := Parse.node_iff.mp hl
  exact ⟨q,by simpa [Marked.tape] using hl,red,ne,by simp [Small],by simp [Small]⟩

/-- State constraints read from outside the block, using only the two flanks. -/
def Gate (D : Data n) (M : Marked n) (p : Decor)
    (i j : State n) (x y : Block n p.1) : Prop :=
  ∃ l r, D.Parse p.2.1 l ∧ D.Parse p.2.2 r ∧
    D.Walk p.1 0 (l ++ M.front) i x ∧ D.Walk p.1 j (M.back ++ r) 0 y

variable {x y x' y' : Block n p₀.1}

theorem Gate.det (h : D.Gate M p₀ i j x y) (h' : D.Gate M p₀ k v x' y') :
    i = k ∧ j = v ∧ x = x' ∧ y = y' := by
  obtain ⟨l,r,hl,hr,hx,hy⟩ := h
  obtain ⟨l',r',hl',hr',hx',hy'⟩ := h'
  obtain rfl := hl.det hl'
  obtain rfl := hr.det hr'
  exact ⟨(hx.det hx').1,(hy.det_back hy').1,(hx.det hx').2,(hy.det_back hy').2⟩

theorem Gate.agree (h : D.Gate M p₀ i j x y) (hm : D.Valid t₀ M)
    (hlow : Low t₀.height p₀) (he : D.Agrees D' t₀.height) :
    D'.Gate M p₀ i j x y := by
  obtain ⟨l,r,hl,hr,hx,hy⟩ := h
  obtain ⟨hh,hk⟩ := hlow
  have he' : D.Agrees D' (t₀.height-1+1) := he.mono (by omega)
  exact ⟨l,r,hl.agree he hh.le,hr.agree he hk.le,
    hx.agree he' (Small.append.mpr ⟨hl.small_iff.mpr (by omega),hm.front⟩),
    hy.agree he' (Small.append.mpr ⟨hm.back,hr.small_iff.mpr (by omega)⟩)⟩

theorem Gate.low_outputs (h : D.Gate M p₀ i j x y) (hm : D.Valid t₀ M)
    (hlow : Low t₀.height p₀) :
    Small t₀.height (embed x) ∧ Small t₀.height (embed y) := by
  obtain ⟨l,r,hl,hr,hx,hy⟩ := h
  obtain ⟨hh,hk⟩ := hlow
  have eq : t₀.height-1+1 = t₀.height := by omega
  have ha : Small (t₀.height-1) (l ++ M.front) :=
    Small.append.mpr ⟨hl.small_iff.mpr (by omega),hm.front⟩
  have hb : Small (t₀.height-1) (M.back ++ r) :=
    Small.append.mpr ⟨hm.back,hr.small_iff.mpr (by omega)⟩
  rw [Small.embedded, Small.embedded]
  exact ⟨by simpa only [eq] using hx.small_iff.mp ha,by simpa only [eq] using hy.small_iff.mp hb⟩


/-- At one level only the marked core still needs a fresh trajectory test. -/
def Transfer (D : Data n) (M : Marked n) (p : Decor) (i j : State n) (M' : Marked n) : Prop :=
  ∃ x u y, D.Gate M p i j x y ∧ D.Walk p.1 i (embed M.core) j u ∧
    M' = ⟨p.1, embed x, u, embed y⟩

theorem Transfer.det {M'' : Marked n} (h : D.Transfer M p₀ i j M')
    (h' : D.Transfer M p₀ k v M'') : i = k ∧ j = v ∧ M' = M'' := by
  obtain ⟨_,_,_,gate,hw,rfl⟩ := h
  obtain ⟨_,_,_,gate',hw',rfl⟩ := h'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gate.det gate'
  obtain rfl := (hw.det hw').2
  exact ⟨rfl,rfl,rfl⟩

theorem Transfer.agree (h : D.Transfer M p₀ i j M') (hm : D.Valid t₀ M)
    (hlow : Low t₀.height p₀) (he : D.Agrees D' (t₀.height+1)) :
    D'.Transfer M p₀ i j M' := by
  obtain ⟨x,u,y,gate,hw,rfl⟩ := h
  exact ⟨x,u,y,gate.agree hm hlow (he.mono (by omega)),
    hw.agree he (Small.embedded.mpr hm.core_bound),rfl⟩

theorem Transfer.length (h : D.Transfer M p₀ i j M') :
    M'.core.length = M.core.length := by
  obtain ⟨x,u,y,gate,hw,rfl⟩ := h
  exact hw.pure_length

theorem Success.unwrap (h : D.Success (wrap t₀ p₀)) : D.Success t₀ :=
  Success.child h (by simp)

theorem Valid.advance (h : D.Valid t₀ M) (hlow : Low t₀.height p₀)
    (hs : D.Success (wrap t₀ p₀)) :
    ∃ i j M', D.Transfer M p₀ i j M' ∧ D.Valid (wrap t₀ p₀) M' := by
  obtain ⟨whole,hwhole⟩ := hs
  obtain ⟨w,out,hc,read,int,red,ne,lit,rfl⟩ := Parse.node_iff.mp hwhole
  obtain ⟨left,rest,hleft,hrest,rfl⟩ := Parse.split hc
  obtain ⟨mid,right,hmid,hright,rfl⟩ := Parse.cons_split hrest
  have he := hmid.det h.parse
  subst mid
  have eq : left ++ (M.tape ++ right) =
      (left ++ M.front) ++ (embed M.core ++ (M.back ++ right)) := by simp [Marked.tape]
  rw [eq] at read
  obtain ⟨i,x,both,hx,hboth,rfl⟩ := Walk.split read
  obtain ⟨j,q,y,hq,hy,rfl⟩ := Walk.split hboth
  have gate : D.Gate M p₀ i j x y := ⟨_,_,hleft,hright,hx,hy⟩
  obtain ⟨hf,hb⟩ := gate.low_outputs h hlow
  refine ⟨i,j,⟨p₀.1,embed x,q,embed y⟩,⟨x,q,y,gate,hq,rfl⟩,
    ?_,?_,?_,?_,?_⟩
  · simpa only [Marked.tape,embed_append] using hwhole
  · exact (List.isChain_append.mp (List.isChain_append.mp red).2.1).1
  · have hlen := hq.pure_length
    intro he
    change q = [] at he
    rw [he,List.length_nil] at hlen
    exact h.ne (List.length_eq_zero_iff.mp hlen.symm)
  · simpa only [height_wrap hlow, Nat.add_sub_cancel] using hf
  · simpa only [height_wrap hlow, Nat.add_sub_cancel] using hb

/-- Port choices are defined even on histories where the side test fails. -/
noncomputable def ports (D : Data n) (M : Marked n) (p : Decor) : State n × State n := by
  classical
  exact if h : ∃ pair : State n × State n, ∃ x y, D.Gate M p pair.1 pair.2 x y then
    Classical.choose h else (0,0)

theorem Gate.ports (h : D.Gate M p₀ i j x y) : D.ports M p₀ = (i,j) := by
  classical
  have hw : ∃ pair : State n × State n, ∃ x y, D.Gate M p₀ pair.1 pair.2 x y :=
    ⟨(i,j),x,y,h⟩
  unfold Data.ports
  rw [dite_eq_left hw]
  obtain ⟨_,_,hg⟩ := hw.choose_spec
  exact Prod.ext (hg.det h).1 (hg.det h).2.1

theorem Transfer.ports (h : D.Transfer M p₀ i j M') (hm : D.Valid t₀ M)
    (hlow : Low t₀.height p₀) (he : D.Agrees D' t₀.height) :
    D'.ports M p₀ = (i,j) := by
  obtain ⟨_,_,_,gate,_⟩ := h
  exact (gate.agree hm hlow he).ports


/-- The permutation estimates use true as the inverse flag.
The free-group alphabet uses true for the positive orientation. -/
def flipWord (u : Block n s) : List (Signed (Letter n s)) :=
  u.map fun z => (z.1,!z.2)

@[simp] theorem flipWord_length : (flipWord u).length = u.length := by simp [flipWord]

theorem flipWord_red (h : FreeGroup.IsReduced u) : Red (flipWord u) := by
  induction u with
  | nil => exact List.IsChain.nil
  | cons z u ih =>
    cases u with
    | nil => exact List.IsChain.singleton _
    | cons y u =>
      have hh := FreeGroup.isReduced_cons_cons.mp h
      exact List.isChain_cons_cons.mpr
        ⟨fun he => congrArg Bool.not (hh.1 he),ih hh.2⟩

/-- The impossible opposite-type input zero receives a dummy value. -/
def address (s : Bool) (z : Signed (Letter n t × State n)) : Signed (Letter n s) :=
  if h : t = s ∨ z.1.2 ≠ 0 then (.child s z.1.1 z.1.2 h,z.2) else (.root s,z.2)

theorem Walk.trace {w : Block n t} (h : D.Walk s i (embed w) j u) :
    readPerm (D.perm s (t := t)) (flipWord w) i = j ∧
    flipWord u = (traceWord (D.perm s (t := t)) i (flipWord w)).map (address s) := by
  induction w generalizing i u with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons z w ih =>
    rcases z with ⟨y,r⟩
    obtain ⟨k,o,w',e,hw,rfl⟩ := Walk.cons_iff.mp h
    obtain ⟨hread,htrace⟩ := ih hw
    cases r
    · have he : D.Forward s k (some ⟨t,y⟩) i o := e
      cases he with
      | letter y k ok =>
        simp [flipWord] at hread htrace
        simp [flipWord, readPerm, traceWord, mark, address, atVertex, source, ok, hread, htrace]
    · have he : D.Forward s i (some ⟨t,y⟩) k o := e
      cases he with
      | letter y i ok =>
        simp [flipWord] at hread htrace
        simp [flipWord, readPerm, traceWord, mark, address, atVertex, source, ok, hread, htrace]

theorem Walk.nonzero {w : Block n t} (h : D.Walk s i (embed w) j u)
    (hn : w ≠ []) (hs : t ≠ s) : i ≠ 0 ∧ j ≠ 0 := by
  constructor
  · intro hi
    subst i
    cases w with
    | nil => contradiction
    | cons z w => exact hs (h.first (some ⟨t,z.1⟩,z.2) rfl)
  · intro hj
    subst j
    have he : w.getLast? ≠ none := by simpa
    cases hh : w.getLast? with
    | none => contradiction
    | some z =>
      apply hs
      apply h.last (some ⟨t,z.1⟩,z.2)
      rw [embed,List.getLast?_map,hh]
      rfl


theorem Transfer.tag (h : D.Transfer M p₀ i j M') : M'.tag = p₀.1 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  rfl

theorem Transfer.walk (h : D.Transfer M p₀ i j M') :
    D.Walk M'.tag i (embed M.core) j M'.core := by
  obtain ⟨_,_,_,_,hw,rfl⟩ := h
  exact hw

theorem Transfer.nonzero (h : D.Transfer M p₀ i j M') (hm : D.Valid t₀ M)
    (hs : M.tag ≠ p₀.1) : i ≠ 0 ∧ j ≠ 0 :=
  h.walk.nonzero hm.ne (by rwa [h.tag])

theorem Forest_lift_symm_succ (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (Forest.lift p).symm i.succ = (p.symm i).succ := by
  apply (Forest.lift p).injective
  simp

def pushState {ι : Type*} (z : Signed (ι × Fin n)) : Signed (ι × State n) :=
  ((z.1.1,z.1.2.succ),z.2)

theorem trace_lift {ι : Type*} (p : ι → Equiv.Perm (Fin n)) (w : List (Signed ι)) (i : Fin n) :
    readPerm (fun y => Forest.lift (p y)) w i.succ = (readPerm p w i).succ ∧
    traceWord (fun y => Forest.lift (p y)) i.succ w = (traceWord p i w).map pushState := by
  induction w generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons z w ih =>
    rcases z with ⟨y,r⟩
    cases r
    · simpa [traceWord,readPerm,atVertex,source,pushState] using ih (p y i)
    · simpa [traceWord,readPerm,atVertex,source,pushState,Forest_lift_symm_succ]
        using ih ((p y).symm i)

theorem Walk.trace_nonzero {w : Block n t} {i j : Fin n}
    (h : D.Walk s i.succ (embed w) j.succ u)
    (p : Letter n t → Equiv.Perm (Fin n))
    (hp : ∀ y : Letter n t, D.perm s y = Forest.lift (p y)) :
    readPerm p (flipWord w) i = j ∧
    flipWord u = (traceWord p i (flipWord w)).map (address s ∘ pushState) := by
  obtain ⟨hr,he⟩ := h.trace
  rw [funext hp] at hr he
  have ht := trace_lift p (flipWord w) i
  rw [ht.1] at hr
  rw [ht.2,List.map_map] at he
  exact ⟨Fin.succ_injective _ hr,he⟩


noncomputable section
open scoped Classical

def initial (D : Data n) (t : ExcTree) : Marked n :=
  if h : ∃ M, D.Valid t M then Classical.choose h else ⟨false,[],[],[]⟩

theorem initial_valid (hs : D.Success t₀) (ht : 0 < t₀.height) :
    D.Valid t₀ (D.initial t₀) := by
  have he : ∃ M, D.Valid t₀ M := by
    cases t₀ with
    | bstep => simp at ht
    | node s ts =>
      obtain ⟨q,hq⟩ := hs.seed
      exact ⟨_,hq⟩
  rw [initial,dite_eq_left he]
  exact he.choose_spec

theorem initial_agree (he : D.Agrees D' t₀.height) : D.initial t₀ = D'.initial t₀ := by
  have hv : D.Valid t₀ = D'.Valid t₀ := by
    funext z
    exact propext ⟨fun h => h.agree he le_rfl, fun h => h.agree he.symm le_rfl⟩
  unfold initial
  rw [hv]

def evolve (D : Data n) (M : Marked n) (p : Decor) : Marked n :=
  if h : ∃ N i j, D.Transfer M p i j N then Classical.choose h else M

theorem Transfer.evolve (h : D.Transfer M p₀ i j M') : D.evolve M p₀ = M' := by
  have hw : ∃ N i j, D.Transfer M p₀ i j N := ⟨_,_,_,h⟩
  rw [Data.evolve,dite_eq_left hw]
  obtain ⟨_,_,ht⟩ := hw.choose_spec
  exact (ht.det h).2.2

end
end Data

namespace Data
noncomputable section
variable {D D' : Data n} {t₀ : ExcTree}
variable {k : ℕ} {x x' : Fin k → Decor} {r : ℕ}

/-- Decorations strictly before r. -/
def before (x : Fin k → Decor) (r : ℕ) := (List.ofFn x).take r

@[simp] theorem before_zero (x : Fin k → Decor) : before x 0 = [] := rfl

@[simp] theorem before_full (x : Fin k → Decor) : before x k = List.ofFn x := by
  simp [before]

theorem before_next (x : Fin k → Decor) (i : Fin k) :
    before x (i.val+1) = before x i.val ++ [x i] := by
  have h : i.val < (List.ofFn x).length := by simp
  simpa [before] using (List.take_concat_get' (List.ofFn x) i.val h).symm

theorem before_eq (hr : r ≤ k) (h : ∀ i : Fin k, i.val < r → x i = x' i) :
    before x r = before x' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let i : Fin k := ⟨r,hr⟩
    rw [before_next x i,before_next x' i,h i (by simp [i]),ih (by omega)
      (fun j hj => h j (by omega))]

def follow (D : Data n) (b : ExcTree) (x : Fin k → Decor) (r : ℕ) : Marked n :=
  (before x r).foldl D.evolve (D.initial b)

@[simp] theorem follow_zero (D : Data n) (b : ExcTree) (x : Fin k → Decor) :
    D.follow b x 0 = D.initial b := rfl

theorem follow_next (D : Data n) (b : ExcTree) (x : Fin k → Decor) (i : Fin k) :
    D.follow b x (i.val+1) = D.evolve (D.follow b x i.val) (x i) := by
  simp [follow,before_next]

theorem Success.chain_base {xs : List Decor} (h : D.Success (chain t₀ xs)) : D.Success t₀ := by
  induction xs generalizing t₀ with
  | nil => exact h
  | cons p xs ih => exact (ih h).unwrap

theorem Success.prefix (h : D.Success (chain t₀ (List.ofFn x))) (r : ℕ) :
    D.Success (chain t₀ (before x r)) := by
  apply Success.chain_base (xs := (List.ofFn x).drop r)
  unfold chain before
  rw [← List.foldl_append,List.take_append_drop]
  exact h

theorem before_height (low : ∀ i : Fin k, Low (t₀.height+i.val) (x i))
    (hr : r ≤ k) : (chain t₀ (before x r)).height = t₀.height + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let i : Fin k := ⟨r,hr⟩
    have ht : (chain t₀ (before x i.val)).height = t₀.height+i.val := ih (by omega)
    have hl := low i
    rw [← ht] at hl
    rw [before_next x i,chain_concat,height_wrap hl,ht]
    rfl

theorem follow_valid (hs : D.Success (chain t₀ (List.ofFn x))) (ht : 0 < t₀.height)
    (low : ∀ i : Fin k, Low (t₀.height+i.val) (x i)) (hr : r ≤ k) :
    D.Valid (chain t₀ (before x r)) (D.follow t₀ x r) ∧
    ∀ E : Data n, D.Agrees E (t₀.height+r) → D.follow t₀ x r = E.follow t₀ x r := by
  induction r with
  | zero =>
    exact ⟨initial_valid hs.chain_base ht, fun _ he => initial_agree he⟩
  | succ r ih =>
    let i : Fin k := ⟨r,hr⟩
    obtain ⟨hv,hp⟩ := ih (by omega)
    have hh := before_height low (Nat.le_of_lt i.isLt)
    have hl := low i
    rw [← hh] at hl
    have hw := hs.prefix (i.val+1)
    rw [before_next,chain_concat] at hw
    obtain ⟨a,b,M',htr,hv'⟩ := hv.advance hl hw
    constructor
    · rw [before_next x i,chain_concat,follow_next D t₀ x i,htr.evolve]
      exact hv'
    · intro E he
      have he' : D.Agrees E ((chain t₀ (before x i.val)).height + 1) := by
        rw [hh]
        exact he
      have htr' := htr.agree hv hl he'
      rw [follow_next D t₀ x i,follow_next E t₀ x i,← hp E (he.mono (by omega)),
        htr.evolve,htr'.evolve]


theorem chain_step (hs : D.Success (chain t₀ (List.ofFn x))) (ht : 0 < t₀.height)
    (low : ∀ i : Fin k, Low (t₀.height+i.val) (x i)) (i : Fin k)
    (he : D.Agrees D' (t₀.height+i.val)) :
    let M := D.follow t₀ x i.val
    let e := D'.ports M (x i)
    D.Transfer M (x i) e.1 e.2 (D.follow t₀ x (i.val+1)) := by
  have hv := (follow_valid hs ht low i.isLt.le).1
  have hh := before_height low i.isLt.le
  have hl := low i
  rw [← hh] at hl
  have hw := hs.prefix (i.val+1)
  rw [before_next,chain_concat] at hw
  obtain ⟨a,b,M',htr,_⟩ := hv.advance hl hw
  dsimp only
  rw [follow_next,htr.evolve,htr.ports hv hl (by rwa [hh])]
  exact htr

variable {R : ℕ} {E F : Forest n R} {π : Fin k → Forest n R → Decor}

theorem agrees_hist (h : E.history r = F.history r) : E.data.Agrees F.data r :=
  fun s _ y hy => Forest.perm_of_history_eq h s y hy

def moves (b : ExcTree) (π : Fin k → Forest n R → Decor) (E : Forest n R)
    (i : Fin k) : Decor := π i (E.history (b.height+i.val))

def requests (b : ExcTree) (π : Fin k → Forest n R → Decor) (i : Fin k) (E : Forest n R) :
    State n × State n := E.data.ports (E.data.follow b (moves b π E) i.val) (π i E)

theorem moves_agree (hr : r ≤ k) (he : E.history (t₀.height+r) = F.history (t₀.height+r)) :
    before (moves t₀ π E) r = before (moves t₀ π F) r := by
  apply before_eq hr
  intro i hi
  unfold moves
  rw [Forest.history_eq_of_le he (Nat.add_le_add_left hi.le _)]

theorem step_requests (hs : E.data.Success (chain t₀ (List.ofFn (moves t₀ π E))))
    (ht : 0 < t₀.height) (low : ∀ i : Fin k, Low (t₀.height+i.val) (moves t₀ π E i)) (i : Fin k) :
    let x := moves t₀ π E
    let e := requests t₀ π i (E.history (t₀.height+i.val))
    E.data.Transfer (E.data.follow t₀ x i.val) (x i) e.1 e.2 (E.data.follow t₀ x (i.val+1)) := by
  let F := E.history (t₀.height+i.val)
  have he : E.history (t₀.height+i.val) = F.history (t₀.height+i.val) :=
    (Forest.history_history _ le_rfl).symm
  have hf : E.data.follow t₀ (moves t₀ π E) i.val = F.data.follow t₀ (moves t₀ π F) i.val := by
    rw [(follow_valid hs ht low i.isLt.le).2 F.data (agrees_hist he)]
    unfold follow
    rw [moves_agree (π := π) i.isLt.le he]
  dsimp only [requests]
  rw [← hf]
  exact chain_step hs ht low i (agrees_hist he)
end
end Data
end Caprace.Schreier

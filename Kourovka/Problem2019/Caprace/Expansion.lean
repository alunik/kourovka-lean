import Caprace.Compact
import Caprace.TreeStats

/-!
# Reading and expanding reduced words

A walk records its ordinary labels and its list of chords at the same time.
For a reduced chord list, reducing the ordinary labels preserves the chord list.
-/

namespace Caprace.Schreier

open FreeGroup
variable {n : ℕ} {s t : Bool}

abbrev Tape (n : ℕ) := List (Gen n × Bool)
abbrev Block (n : ℕ) (s : Bool) := List (Letter n s × Bool)
abbrev State (n : ℕ) := Fin (n+1)

def embed (u : Block n s) : Tape n := u.map fun z => (some ⟨s,z.1⟩,z.2)

@[simp] theorem embed_nil : embed ([] : Block n s) = [] := rfl

@[simp] theorem embed_cons (x : Letter n s) (r : Bool) (u : Block n s) :
    embed ((x,r)::u) = (some ⟨s,x⟩,r)::embed u := rfl

@[simp] theorem embed_append (u v : Block n s) : embed (u ++ v) = embed u ++ embed v :=
  List.map_append

def mark (o : Option (Letter n s)) (r : Bool) : Block n s :=
  match o with
  | none => []
  | some y => [(y,r)]

namespace Data

variable (D : Data n)

/-- Positive edges in the path graph. The only b chord is the return to zero. -/
inductive Forward (s : Bool) : State n → Gen n → State n → Option (Letter n s) → Prop
  | line (i j : State n) (h : i.val+1 = j.val) : Forward s i none j none
  | wrap : Forward s (Fin.last n) none 0 (some (.root s))
  | letter {t : Bool} (y : Letter n t) (i : State n) (ok : t = s ∨ i ≠ 0) :
      Forward s i (some ⟨t,y⟩) (D.perm s y i) (some (.child s y i ok))

def Edge (s : Bool) (i : State n) (z : Gen n × Bool) (j : State n)
    (o : Option (Letter n s)) : Prop :=
  if z.2 then D.Forward s i z.1 j o else D.Forward s j z.1 i o

/-- A walk omits the opposite-type loops at zero. All other chords are output. -/
inductive Walk (s : Bool) : State n → Tape n → State n → Block n s → Prop
  | nil (i : State n) : Walk s i [] i []
  | cons {i j k : State n} {z : Gen n × Bool} {o : Option (Letter n s)} {l : Tape n}
      {u : Block n s} (e : D.Edge s i z j o) (w : Walk s j l k u) :
      Walk s i (z::l) k (mark o z.2 ++ u)

variable {D} {i j k v : State n} {g : Gen n} {r : Bool}
  {p q : Option (Letter n s)} {l l' : Tape n} {u u' : Block n s}

theorem Forward.det (h : D.Forward s i g j p) (h' : D.Forward s i g k q) :
    j = k ∧ p = q := by
  cases h <;> cases h'
  · exact ⟨Fin.ext (by omega), rfl⟩
  · simp_all; omega
  · simp_all; omega
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem Forward.det_back (h : D.Forward s i g k p) (h' : D.Forward s j g k q) :
    i = j ∧ p = q := by
  cases h with
  | line i k h =>
    cases h' with
    | line j k he => exact ⟨Fin.ext (by omega), rfl⟩
    | wrap => simp at h
  | wrap =>
    cases h' with
    | line _ _ he => simp at he
    | wrap => exact ⟨rfl,rfl⟩
  | letter y i ok =>
    suffices ∀ k' q', D.Forward s j (some ⟨_,y⟩) k' q' →
        D.perm s y i = k' → i = j ∧ some (.child s y i ok) = q' from
      this _ _ h' rfl
    intro k' q' he hk
    cases he with
    | letter y j ok' =>
      have e := (D.perm s y).injective hk
      subst j
      exact ⟨rfl,rfl⟩

theorem Edge.reverse_det (h : D.Edge s i (g,r) j p) (h' : D.Edge s j (g,!r) k q) :
    i = k ∧ p = q := by
  cases r
  · exact Forward.det h h'
  · exact Forward.det_back h h'

theorem Walk.append (h : D.Walk s i l j u) (h' : D.Walk s j l' k u') :
    D.Walk s i (l ++ l') k (u ++ u') := by
  induction h with
  | nil => simpa using h'
  | cons e _ ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .cons e (ih h')

theorem Walk.cons_iff {z : Gen n × Bool} :
    D.Walk s i (z :: l) k u ↔
      ∃ j o w, D.Edge s i z j o ∧ D.Walk s j l k w ∧ u = mark o z.2 ++ w := by
  constructor
  · intro h
    cases h with
    | cons e w => exact ⟨_,_,_,e,w,rfl⟩
  · rintro ⟨_,_,_,e,w,rfl⟩
    exact .cons e w

theorem Walk.cancel_head (h : D.Walk s i ((g,r)::(g,!r)::l) k u)
    (hu : IsReduced u) : D.Walk s i l k u := by
  obtain ⟨j,p,w,e,h',rfl⟩ := cons_iff.mp h
  obtain ⟨i',p',w',e',h'',rfl⟩ := cons_iff.mp h'
  obtain ⟨rfl,rfl⟩ := e.reverse_det e'
  cases p with
  | none => exact h''
  | some y =>
    change IsReduced ((y,r)::(y,!r)::w') at hu
    have he : r = !r := (isReduced_cons_cons.mp hu).1 rfl
    cases r <;> contradiction

theorem Walk.cancel (h : D.Walk s i (l' ++ (g,r)::(g,!r)::l) k u)
    (hu : IsReduced u) : D.Walk s i (l' ++ l) k u := by
  induction l' generalizing i u with
  | nil => exact h.cancel_head hu
  | cons z l' ih =>
    obtain ⟨j,o,w,e,hw,rfl⟩ := cons_iff.mp h
    have hr : IsReduced w := (List.isChain_append.mp hu).2.1
    exact .cons e (ih hw hr)

theorem Walk.red (h : D.Walk s i l k u) (hu : IsReduced u) (hr : Red l l') :
    D.Walk s i l' k u := by
  induction hr with
  | refl => exact h
  | tail _ step ih =>
    cases step with
    | not => exact ih.cancel hu

variable (D)

theorem line_paths (s : Bool) (i : State n) :
    (∃ l, D.Walk s 0 l i []) ∧ (∃ l, D.Walk s i l 0 []) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact ⟨⟨[], .nil _⟩, ⟨[], .nil _⟩⟩
  | succ i ih =>
    obtain ⟨⟨l,hl⟩,⟨l',hl'⟩⟩ := ih (by omega)
    let j : State n := ⟨i, by omega⟩
    let k : State n := ⟨i+1, hi⟩
    have e : D.Forward s j none k none := .line _ _ rfl
    have r : D.Walk s j [(none,true)] k [] :=
      .cons (o := none) (j := k) e (.nil k)
    exact ⟨⟨_,hl.append r⟩, ⟨(none,false)::l',.cons (o := none) (j := j) e hl'⟩⟩

theorem chord_walk (x : Letter n s) (r : Bool) : ∃ l, D.Walk s 0 l 0 [(x,r)] := by
  have h : ∃ i g j, D.Forward s i g j (some x) := by
    cases x with
    | root => exact ⟨_,_,_,.wrap⟩
    | child _ y i ok => exact ⟨_,_,_,.letter y i ok⟩
  obtain ⟨i,g,j,h⟩ := h
  obtain ⟨i',j',e⟩ : ∃ i' j', D.Edge s i' (g,r) j' (some x) := by
    cases r
    · exact ⟨j,i,h⟩
    · exact ⟨i,j,h⟩
  obtain ⟨_,hl⟩ := (D.line_paths s i').1
  obtain ⟨_,hr⟩ := (D.line_paths s j').2
  exact ⟨_,hl.append (.cons e hr)⟩

theorem block_walk (u : Block n s) : ∃ l, D.Walk s 0 l 0 u := by
  induction u with
  | nil => exact ⟨[], .nil _⟩
  | cons z u ih =>
    obtain ⟨l,h⟩ := D.chord_walk z.1 z.2
    obtain ⟨l',h'⟩ := ih
    exact ⟨_,h.append h'⟩

theorem reduced_block_walk (hu : IsReduced u) :
    ∃ l, IsReduced l ∧ D.Walk s 0 l 0 u := by
  classical
  obtain ⟨l,h⟩ := D.block_walk u
  exact ⟨(FreeGroup.mk l).toWord, isReduced_toWord, h.red hu (by rw [toWord_mk]; exact reduce.red)⟩

def value (l : Tape n) : F := D.expand (FreeGroup.mk l)

@[simp] theorem value_nil : D.value [] = 1 := map_one D.expand

@[simp] theorem value_append (l l' : Tape n) :
    D.value (l ++ l') = D.value l * D.value l' := by
  simp only [value, ← FreeGroup.mul_mk, _root_.map_mul]

@[simp] theorem value_pos (g : Gen n) : D.value [(g,true)] = D.gen g :=
  lift_apply_of

@[simp] theorem value_neg (g : Gen n) : D.value [(g,false)] = (D.gen g)⁻¹ := by
  simp [value, expand, FreeGroup.lift_mk]

theorem value_mark_neg (p : Option (Letter n s)) :
    D.value (embed (mark p false)) = (D.value (embed (mark p true)))⁻¹ := by
  cases p <;> simp [mark]

variable {D}

theorem Forward.eval (h : D.Forward s i g j p) :
    axis s * b ^ i.val * D.gen g = D.value (embed (mark p true)) * (axis s * b ^ j.val) := by
  cases h with
  | line i j he =>
    simp [mark, gen, ← he, pow_succ, mul_assoc]
  | wrap =>
    simp [mark, gen, image, pow_succ, mul_assoc]
  | letter y i ok =>
    simp [mark, gen, image, mul_assoc]

theorem Edge.eval {z : Gen n × Bool} (h : D.Edge s i z j p) :
    axis s * b ^ i.val * D.value [z] =
      D.value (embed (mark p z.2)) * (axis s * b ^ j.val) := by
  rcases z with ⟨g,r⟩
  cases r
  · have he := Forward.eval (D := D) (s := s) (i := j) (g := g) (j := i) (p := p) h
    simp only [value_neg, value_mark_neg]
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    exact he.symm
  · rw [value_pos]
    exact Forward.eval h

theorem Walk.eval (h : D.Walk s i l j u) :
    axis s * b ^ i.val * D.value l = D.value (embed u) * (axis s * b ^ j.val) := by
  induction h with
  | nil => simp
  | @cons i j k z o l u e h ih =>
    rw [show z :: l = [z] ++ l from rfl, value_append, ← mul_assoc, e.eval,
      mul_assoc, ih, embed_append, value_append, mul_assoc]

theorem Walk.close (h : D.Walk s 0 l 0 u) :
    D.value (embed u) = axis s * D.value l * (axis s)⁻¹ := by
  have he := h.eval
  simp only [Fin.val_zero, pow_zero, mul_one] at he
  rw [he, mul_assoc, mul_inv_cancel, mul_one]


/-- Bound on heights in an embedded block, with b assigned height zero. -/
def depth : Gen n → ℕ
  | none => 0
  | some ⟨_,y⟩ => y.height

def Small (h : ℕ) (l : Tape n) : Prop := ∀ x ∈ l, depth x.1 ≤ h

def Allowed (s : Bool) : Gen n → Prop
  | none => True
  | some ⟨t,_⟩ => t = s

theorem Forward.allowed (h : D.Forward s i g j p) (hi : i = 0 ∨ j = 0) :
    Allowed s g := by
  cases h with
  | line => trivial
  | wrap => trivial
  | @letter t y i ok =>
    change t = s
    by_contra hn
    have hne := ok.resolve_left hn
    exact hne (hi.elim id (fun he => (D.perm s y).injective (he.trans (D.fix s y hn).symm)))

theorem Edge.allowed {z : Gen n × Bool} (h : D.Edge s i z j p) (hi : i = 0 ∨ j = 0) :
    Allowed s z.1 := by
  unfold Edge at h
  split at h
  · exact h.allowed hi
  · exact h.allowed hi.symm

theorem Walk.first (h : D.Walk s 0 l j u) :
    ∀ z ∈ l.head?, Allowed s z.1 := by
  cases h with
  | nil => simp
  | cons e _ => simpa using e.allowed (Or.inl rfl)

theorem Walk.last_aux (h : D.Walk s i l j u) (hj : j = 0) :
    ∀ z ∈ l.getLast?, Allowed s z.1 := by
  induction h with
  | nil => simp
  | @cons i j k z o l u e h ih =>
    cases l with
    | nil =>
      cases h
      simpa using e.allowed (Or.inr hj)
    | cons y l => exact ih hj

theorem Walk.last (h : D.Walk s i l 0 u) :
    ∀ z ∈ l.getLast?, Allowed s z.1 := h.last_aux rfl

theorem Forward.small {m : ℕ} (h : D.Forward s i g j p)
    (hm : ∀ y ∈ mark p r, y.1.height ≤ m+1) : depth g ≤ m := by
  cases h with
  | line => exact Nat.zero_le _
  | wrap => exact Nat.zero_le _
  | letter y i ok =>
    have hy := hm _ (List.mem_singleton_self _)
    exact Nat.le_of_succ_le_succ hy

theorem Edge.small {m : ℕ} {z : Gen n × Bool} (h : D.Edge s i z j p)
    (hm : ∀ y ∈ mark p z.2, y.1.height ≤ m+1) : depth z.1 ≤ m := by
  unfold Edge at h
  split at h <;> exact h.small hm

theorem Walk.small {m : ℕ} (h : D.Walk s i l j u)
    (hm : ∀ y ∈ u, y.1.height ≤ m+1) : Small m l := by
  induction h with
  | nil => intro x hx; contradiction
  | @cons i j k z o l u e h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact e.small (fun y hy => hm _ (List.mem_append_left _ hy))
    · exact ih (fun y hy => hm _ (List.mem_append_right _ hy)) x hx

/-- Validity of a proposed list of parse trees, with the resulting tape.
A node is accepted only for an interior with the specified closed walk. -/
inductive Parse (D : Data n) : List ExcTree → Tape n → Prop
  | nil : Parse D [] []
  | bstep (r : Bool) {ts l} (tail : Parse D ts l) :
      Parse D (.bstep r :: ts) ((none,r)::l)
  | node {s : Bool} {cs ts : List ExcTree} {v l : Tape n} {u : Block n s}
      (child : Parse D cs v) (read : D.Walk s 0 v 0 u)
      (interior : IsReduced v) (reduced : IsReduced u) (ne : u ≠ []) (literal : IsReduced (ExcTree.node s cs).word)
      (tail : Parse D ts l) :
      Parse D (.node s cs :: ts) (embed u ++ l)

def Success (D : Data n) (t : ExcTree) : Prop := ∃ l, D.Parse [t] l

theorem Parse.append {ts rs : List ExcTree} (h : D.Parse ts l) (h' : D.Parse rs l') :
    D.Parse (ts ++ rs) (l ++ l') := by
  induction h with
  | nil => exact h'
  | bstep r _ ih => exact .bstep r ih
  | node child read int red ne lit _ _ ih =>
    rw [List.append_assoc]
    exact .node child read int red ne lit ih

theorem Parse.value_eq {ts : List ExcTree} (h : D.Parse ts l) :
    D.value l = FreeGroup.mk (ExcTree.words ts) := by
  induction h with
  | nil => exact D.value_nil
  | @bstep r ts l h ih =>
    rw [show (none,r)::l = [(none,r)] ++ l from rfl, value_append, ih,
      ExcTree.words_cons, ← mul_mk]
    cases r <;> simp only [value_pos, value_neg] <;> rfl
  | @node s cs ts v l u child read int red ne lit tail ih ih' =>
    rw [value_append, read.close, ih, ih', ExcTree.words_cons, ← mul_mk]
    congr 1
    rw [ExcTree.word_node, show (false,s)::(ExcTree.words cs ++ [(false,!s)]) =
      [(false,s)] ++ (ExcTree.words cs ++ [(false,!s)]) from rfl,
      ← mul_mk, ← mul_mk, ← mul_assoc]
    cases s <;> rfl



def firstSym : Gen n × Bool → Bool × Bool
  | (none,r) => (true,r)
  | (some ⟨s,_⟩,_) => (false,s)

def lastSym : Gen n × Bool → Bool × Bool
  | (none,r) => (true,r)
  | (some ⟨s,_⟩,_) => (false,!s)

open ExcTree

/-- A parse with no cancellation and prescribed outer letters. -/
structure Match (D : Data n) (l : Tape n) (ts : List ExcTree) : Prop where
  parse : D.Parse ts l
  reduced : IsReduced (words ts)
  first : (words ts).head? = l.head?.map firstSym
  last : (words ts).getLast? = l.getLast?.map lastSym

variable {ts rs : List ExcTree}

private theorem option_preimage {α β : Type*} {v : Option α} {f : α → β} {y : β}
    (h : y ∈ v.map f) : ∃ x ∈ v, f x = y := by
  cases v with
  | none => contradiction
  | some x => exact ⟨x,rfl,Option.some.inj h⟩

theorem Match.append (h : D.Match l ts) (h' : D.Match l' rs)
    (ok : ∀ x ∈ l.getLast?, ∀ y ∈ l'.head?, (lastSym x).1 = (firstSym y).1 →
        (lastSym x).2 = (firstSym y).2) :
    D.Match (l ++ l') (ts ++ rs) := by
  refine ⟨h.parse.append h'.parse, ?_, ?_, ?_⟩
  · rw [words_append]
    refine List.isChain_append.mpr ⟨h.reduced,h'.reduced,?_⟩
    intro x hx y hy
    rw [h.last] at hx
    rw [h'.first] at hy
    obtain ⟨x,hx',rfl⟩ := option_preimage hx
    obtain ⟨y,hy',rfl⟩ := option_preimage hy
    exact ok x hx' y hy'
  · rw [words_append, List.head?_append, h.first, h'.first, List.head?_append]
    cases l.head? <;> rfl
  · rw [words_append, List.getLast?_append, h.last, h'.last, List.getLast?_append]
    cases l'.getLast? <;> rfl

theorem Match.nil : D.Match [] [] := ⟨.nil, .nil, rfl, rfl⟩

theorem Match.bstep (r : Bool) : D.Match [(none,r)] [.bstep r] :=
  ⟨.bstep _ .nil, .singleton, rfl, rfl⟩

theorem Match.nonempty (h : D.Match l ts) (hl : l ≠ []) : words ts ≠ [] := by
  intro he
  have hh := h.first
  rw [he] at hh
  cases l <;> simp_all

theorem Match.wrap_reduced (h : D.Match l ts) (read : D.Walk s 0 l 0 u) (ne : u ≠ []) :
    IsReduced (node s ts).word := by
  have hw := h.nonempty (by intro he; subst l; cases read; exact ne rfl)
  have hp : IsReduced ([(false,s)] ++ words ts) := by
    refine List.isChain_append.mpr ⟨.singleton _, h.reduced, ?_⟩
    intro x hx y hy
    simp at hx
    subst x
    rw [h.first] at hy
    obtain ⟨⟨g,r⟩,hy',rfl⟩ := option_preimage hy
    have ha := read.first _ hy'
    rcases g with _ | ⟨t,z⟩
    · simp [firstSym]
    · exact fun _ => (show t = s from ha).symm
  have hs : IsReduced (words ts ++ [(false,!s)]) := by
    refine List.isChain_append.mpr ⟨h.reduced, .singleton _, ?_⟩
    intro x hx y hy
    simp at hy
    subst y
    rw [h.last] at hx
    obtain ⟨⟨g,r⟩,hx',rfl⟩ := option_preimage hx
    have ha := read.last _ hx'
    rcases g with _ | ⟨t,z⟩
    · simp [lastSym]
    · exact fun _ => congrArg Bool.not (show t = s from ha)
  exact hp.append_overlap hs hw

theorem Match.wrap (h : D.Match l ts) (read : D.Walk s 0 l 0 u) (int : IsReduced l) (ne : u ≠ [])
    (red : IsReduced u) : D.Match (embed u) [.node s ts] := by
  have hr := h.wrap_reduced read ne
  refine ⟨?_, by simpa using hr, ?_, ?_⟩
  · simpa using Parse.node h.parse read int red ne hr Parse.nil
  · cases u with
    | nil => contradiction
    | cons z u => rfl
  · simp only [words_cons, word_node, words_nil, List.append_nil, embed,
      List.getLast?_map]
    have he : u.getLast? ≠ none := by simpa
    cases hlast : u.getLast? with
    | none => contradiction
    | some z =>
      change ((false,s) :: words ts ++ [(false,!s)]).getLast? = some (false,!s)
      exact List.getLast?_concat


def StartsOther (s : Bool) (l : Tape n) : Prop :=
  ∀ z ∈ l.head?, ∀ y : Letter n s, z.1 ≠ some ⟨s,y⟩

theorem split_run (s : Bool) (l : Tape n) :
    ∃ (u : Block n s) (r : Tape n), l = embed u ++ r ∧ StartsOther s r := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp [StartsOther]⟩
  | cons z l ih =>
    rcases z with ⟨_ | ⟨t,y⟩, r⟩
    · exact ⟨[],_,rfl,by simp [StartsOther]⟩
    · by_cases h : t = s
      · subst t
        obtain ⟨u,tail,rfl,ht⟩ := ih
        exact ⟨(y,r)::u,tail,rfl,ht⟩
      · refine ⟨[],_,rfl,?_⟩
        intro z hz y' e
        simp at hz
        subst z
        exact h (congrArg Sigma.fst (Option.some.inj e))

theorem join_run (ho : StartsOther s l) :
    ∀ x ∈ (embed u).getLast?, ∀ y ∈ l.head?, (lastSym x).1 = (firstSym y).1 →
        (lastSym x).2 = (firstSym y).2 := by
  intro x hx y hy
  rw [embed,List.getLast?_map] at hx
  obtain ⟨z,_,rfl⟩ := option_preimage hx
  rcases y with ⟨_ | ⟨t,w⟩,r⟩
  · simp [firstSym,lastSym]
  · have ht : t ≠ s := by
      intro h
      subst t
      exact ho _ hy w rfl
    change _ → (!s) = t
    cases t <;> cases s <;> simp_all

theorem join_b {r : Bool} (hr : IsReduced ((none,r)::l)) :
    ∀ x ∈ ([(none,r)] : Tape n).getLast?, ∀ y ∈ l.head?,
       (lastSym x).1 = (firstSym y).1 → (lastSym x).2 = (firstSym y).2 := by
  intro x hx y hy
  simp at hx
  subst x
  obtain ⟨l',rfl⟩ := List.head?_eq_some_iff.mp hy
  rcases y with ⟨_ | ⟨t,w⟩,r'⟩
  · exact fun _ => (isReduced_cons_cons.mp hr).1 rfl
  · simp [firstSym,lastSym]

theorem unembed_reduced (h : IsReduced (embed u)) : IsReduced u := by
  induction u with
  | nil => simp
  | cons z u ih =>
    cases u with
    | nil => simp
    | cons y u =>
      rw [isReduced_cons_cons]
      rw [embed, List.map_cons, List.map_cons, isReduced_cons_cons] at h
      exact ⟨fun he => h.1 (by simp [he]),ih h.2⟩

theorem unembed_small {m : ℕ} (h : Small m (embed u)) :
    ∀ y ∈ u, y.1.height ≤ m := by
  intro y hy
  exact h _ (List.mem_map_of_mem hy)

theorem Letter_height_pos (x : Letter n s) : 0 < x.height := by
  cases x <;> simp [Letter.height]

variable (D)

/-- Expand any tape assuming the result for its maximal single-type subwords. -/
theorem assemble (m : ℕ)
    (blocks : ∀ {s} (u : Block n s), IsReduced u → u ≠ [] →
      (∀ y ∈ u, y.1.height ≤ m) → ∃ cs, D.Match (embed u) [.node s cs])
    (l : Tape n) (hr : IsReduced l) (hm : Small m l) :
    ∃ ts, D.Match l ts := by
  match l with
  | [] => exact ⟨[], .nil⟩
  | (none,r)::l =>
    have hl : IsReduced l := List.isChain_cons.mp hr |>.2
    obtain ⟨ts,ht⟩ := assemble m blocks l hl
      (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    exact ⟨_, (Match.bstep r).append ht (join_b hr)⟩
  | (some ⟨s,y⟩,r)::l =>
    obtain ⟨u,tail,he,ho⟩ := split_run s l
    have ht : tail.length < ((some ⟨s,y⟩,r)::l : Tape n).length := by
      rw [he,List.length_cons,List.length_append]
      omega
    let v : Block n s := (y,r)::u
    have eq : ((some ⟨s,y⟩,r)::l : Tape n) = embed v ++ tail := by rw [he]; rfl
    rw [eq] at hr hm ⊢
    have hc := List.isChain_append.mp hr
    obtain ⟨cs,hc'⟩ := blocks v (unembed_reduced hc.1) (List.cons_ne_nil _ _)
      (unembed_small (fun x hx => hm x (List.mem_append_left _ hx)))
    obtain ⟨ts,ht⟩ := assemble m blocks tail hc.2.1
      (fun x hx => hm x (List.mem_append_right _ hx))
    exact ⟨_, hc'.append ht (join_run ho)⟩
termination_by l.length

theorem expand_bounded (m : ℕ) (l : Tape n) (hr : IsReduced l) (hm : Small m l) :
    ∃ ts, D.Match l ts := by
  induction m generalizing l with
  | zero =>
    refine D.assemble 0 ?_ l hr hm
    intro s u _ ne hu
    cases u with
    | nil => contradiction
    | cons z u => exact False.elim ((Nat.not_lt_of_ge (hu z (by simp))) (Letter_height_pos z.1))
  | succ m ih =>
    refine D.assemble (m+1) ?_ l hr hm
    intro s u red ne hu
    obtain ⟨v,hv,walk⟩ := D.reduced_block_walk red
    obtain ⟨cs,hcs⟩ := ih v hv (walk.small hu)
    exact ⟨cs, hcs.wrap walk hv ne red⟩


theorem expand_reduced (l : Tape n) (hr : IsReduced l) : ∃ ts, D.Match l ts := by
  have hb : ∃ m, Small m l := by
    clear hr
    induction l with
    | nil => exact ⟨0,by simp [Small]⟩
    | cons x l ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨max (depth x.1) m, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_max_left _ _
      · exact (hm z hz).trans (le_max_right _ _)
  obtain ⟨m,hm⟩ := hb
  exact D.expand_bounded m l hr hm

theorem word_of_mem {g : F} (hg : g ∈ D.K) :
    ∃ ts l, D.Match l ts ∧ g.toWord = words ts := by
  classical
  obtain ⟨x,rfl⟩ := hg
  obtain ⟨ts,ht⟩ := D.expand_reduced x.toWord isReduced_toWord
  refine ⟨ts,x.toWord,ht,?_⟩
  have he := ht.parse.value_eq
  rw [value,mk_toWord] at he
  rw [he,toWord_mk,ht.reduced.reduce_eq]

variable {D} {m : ℕ}

theorem Small.embedded :
    Small m (embed u) ↔ ∀ x ∈ u, x.1.height ≤ m := by
  refine ⟨unembed_small,?_⟩
  intro h x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact h z hz

theorem Small.append : Small m (l ++ l') ↔ Small m l ∧ Small m l' := by
  constructor
  · exact fun h => ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · rintro ⟨h,h'⟩ x hx
    exact (List.mem_append.mp hx).elim (h x) (h' x)

theorem Forward.high (h : D.Forward s i g j p) (hm : depth g ≤ m) :
    ∀ y ∈ mark p r, y.1.height ≤ m+1 := by
  cases h <;> simp_all [mark,Letter.height,depth]

theorem Edge.high {z : Gen n × Bool} (h : D.Edge s i z j p) (hm : depth z.1 ≤ m) :
    ∀ y ∈ mark p z.2, y.1.height ≤ m+1 := by
  unfold Edge at h
  split at h <;> exact h.high hm

theorem Walk.small_iff (h : D.Walk s i l j u) :
    Small m l ↔ (∀ y ∈ u, y.1.height ≤ m+1) := by
  refine ⟨?_,h.small⟩
  induction h with
  | nil => simp
  | @cons i j k z o l u e h ih =>
    intro hm y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact e.high (hm z (List.mem_cons_self ..)) y hy
    · exact ih (fun x hx => hm _ (List.mem_cons_of_mem _ hx)) y hy

theorem Walk.length_le (h : D.Walk s i l j u) : u.length ≤ l.length := by
  induction h with
  | nil => exact le_rfl
  | @cons _ _ _ _ o _ _ _ _ ih =>
    cases o <;> simp [mark] <;> omega

theorem Parse.length_le (h : D.Parse ts l) : l.length ≤ bSteps ts := by
  induction h with
  | nil => exact le_rfl
  | bstep r _ ih => simp; omega
  | node _ read _ _ _ _ _ ih ih' =>
    have := read.length_le
    simp [embed]
    omega

theorem Parse.small_iff (h : D.Parse ts l) : Small m l ↔ maxHeight ts ≤ m := by
  induction h generalizing m with
  | nil => simp [Small]
  | bstep r _ ih => simp [Small, depth, ← ih]
  | @node s cs ts v l u child read int red ne lit tail ih ih' =>
    rw [Small.append, Small.embedded, ih', maxHeight_cons, height_node, max_le_iff]
    cases m with
    | zero =>
      cases u with
      | nil => contradiction
      | cons z u => simp [Nat.ne_of_gt (Letter_height_pos z.1)]
    | succ m =>
      rw [← read.small_iff, ih, Nat.succ_le_succ_iff]


/-- At height zero a reduced tape is a string of b steps in one direction. -/
theorem Small.zero_dir (h : Small 0 l) (hr : IsReduced l) :
    ∃ r, ∀ z ∈ l, z = (none,r) := by
  have hg : ∀ z ∈ l, z.1 = none := by
    rintro ⟨_ | ⟨t,x⟩,r⟩ hz
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge (h _ hz)) (Letter_height_pos x))
  clear h
  induction l with
  | nil => exact ⟨true, by simp⟩
  | cons z l ih =>
    have hz := hg z (List.mem_cons_self ..)
    have htail := (List.isChain_cons.mp hr).2
    obtain ⟨r,hw⟩ := ih htail (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    cases l with
    | nil =>
      refine ⟨z.2,?_⟩
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact Prod.ext hz rfl
    | cons y l =>
      have hy := hw y (List.mem_cons_self ..)
      have he : z.2 = y.2 := (isReduced_cons_cons.mp hr).1
        (hz.trans (congrArg Prod.fst hy).symm)
      refine ⟨r,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Prod.ext hz (he.trans (congrArg Prod.snd hy))
      · exact hw x hx

theorem Walk.short_pos (h : D.Walk s i l j u)
    (hb : ∀ z ∈ l, z = (none,true)) (hs : i.val + l.length ≤ n) : u = [] := by
  induction h with
  | nil => rfl
  | @cons i j k z o l u e h ih =>
    have hz := hb z (List.mem_cons_self ..)
    subst z
    have he : D.Forward s i none j o := e
    rw [List.length_cons] at hs
    cases he with
    | line i j hij =>
      exact ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by omega)
    | wrap => simp at hs

theorem Walk.short_neg (h : D.Walk s i l j u)
    (hb : ∀ z ∈ l, z = (none,false)) (hs : j.val + l.length ≤ n) :
    u = [] ∧ i.val = j.val + l.length := by
  induction h with
  | nil => simp
  | @cons i j k z o l u e h ih =>
    have hz := hb z (List.mem_cons_self ..)
    subst z
    have he : D.Forward s j none i o := e
    rw [List.length_cons] at hs
    obtain ⟨rfl,hj⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by omega)
    cases he with
    | line j i hji => exact ⟨rfl, by rw [List.length_cons]; omega⟩
    | wrap => simp at hj; omega

theorem Walk.leaf_bound (h : D.Walk s 0 l 0 u) (hr : IsReduced l)
    (hc : Small 0 l) (hu : u ≠ []) : n+1 ≤ l.length := by
  by_contra! hs
  have hl : (0 : State n).val + l.length ≤ n := by simp; omega
  obtain ⟨r,hw⟩ := hc.zero_dir hr
  cases r with
  | false => exact hu (h.short_neg hw hl).1
  | true => exact hu (h.short_pos hw hl)

/-- It suffices to rule out short, retained, successful bad nodes. -/
def NoBad (D : Data n) (R : ℕ) : Prop :=
  ∀ (s : Bool) (cs : List ExcTree), D.Success (.node s cs) →
    Retained (n+1) (.node s cs) → (node s cs).word.length ≤ R →
    (node s cs).aCount < (node s cs).bCount

theorem Parse.retained {R : ℕ} (h : D.Parse ts l) (good : D.NoBad R)
    (hR : (words ts).length ≤ R) : RetainedAll (n+1) ts := by
  induction h with
  | nil => trivial
  | bstep r tail ih =>
    refine ⟨trivial, by simp, ih ?_⟩
    rw [words_cons,List.length_append] at hR
    omega
  | @node s cs ts v l u child read int red ne lit tail ih ih' =>
    rw [words_cons,List.length_append] at hR
    have hnode : (ExcTree.node s cs).word.length ≤ R := by omega
    have hcs : (words cs).length ≤ R := by
      simp only [word_node,List.length_cons,List.length_append] at hnode
      omega
    have hs : D.Success (.node s cs) :=
      ⟨_, Parse.node child read int red ne lit .nil⟩
    have ht : Retained (n+1) (.node s cs) := by
      refine ⟨fun he => ?_, ih hcs⟩
      exact (read.leaf_bound int (child.small_iff.mpr (le_of_eq he)) ne).trans child.length_le
    exact ⟨ht,good s cs hs ht hnode,ih' (by omega)⟩

private theorem bias_forest (ts : List ExcTree) (h : RetainedAll (n+1) ts)
    (hne : words ts ≠ []) : 2 * nodeCount ts < bSteps ts := by
  induction ts with
  | nil => contradiction
  | cons t ts ih =>
    rw [retainedAll_cons] at h
    have ht := h.2.1
    rw [aCount] at ht
    rw [nodeCount_cons,bSteps_cons]
    by_cases he : words ts = []
    · have hz := length_words ts
      rw [he,List.length_nil] at hz
      omega
    · have := ih h.2.2 he
      omega

theorem NoBad.biasUpTo {R : ℕ} (good : D.NoBad R) : D.biasUpTo R := by
  intro g hg hn hr
  obtain ⟨ts,l,hm,he⟩ := D.word_of_mem hg
  have hne : words ts ≠ [] := fun h => hn (FreeGroup.toWord_eq_nil_iff.mp (he.trans h))
  rw [he] at hr ⊢
  rw [aSteps_eq,bSteps_eq]
  exact bias_forest ts (hm.parse.retained good hr) hne


theorem Parse.cons_split {t : ExcTree} (h : D.Parse (t::ts) l) :
    ∃ a b, D.Parse [t] a ∧ D.Parse ts b ∧ l = a ++ b := by
  cases h with
  | bstep r tail => exact ⟨_,_,.bstep r .nil, tail,rfl⟩
  | node child read int red ne lit tail =>
    exact ⟨_,_,.node child read int red ne lit .nil,tail,by simp⟩

theorem Parse.split (h : D.Parse (ts ++ rs) l) :
    ∃ a b, D.Parse ts a ∧ D.Parse rs b ∧ l = a ++ b := by
  induction ts generalizing l with
  | nil => exact ⟨[], _, .nil, h, rfl⟩
  | cons t ts ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := Parse.cons_split h
    obtain ⟨c,d,hc,hd,rfl⟩ := ih hb
    exact ⟨_,_,ha.append hc,hd,(List.append_assoc _ _ _).symm⟩

theorem Parse.member (h : D.Parse ts l) {t : ExcTree} (ht : t ∈ ts) : D.Success t := by
  obtain ⟨us,vs,rfl⟩ := List.append_of_mem ht
  obtain ⟨_,_,_,hv,_⟩ := Parse.split h
  obtain ⟨a,_,ha,_,_⟩ := Parse.cons_split hv
  exact ⟨a,ha⟩

theorem Success.child (h : D.Success (.node s ts)) {t : ExcTree} (ht : t ∈ ts) :
    D.Success t := by
  obtain ⟨_,hc⟩ := h
  cases hc with
  | node child _ _ _ _ _ _ => exact child.member ht

theorem retained_child {d : ℕ} (hr : Retained d (.node s ts))
    {t : ExcTree} (ht : t ∈ ts) : Retained d t :=
  (retainedAll_iff.mp ((retained_node _ _ _).mp hr).2 t ht).1

theorem Edge.det {z : Gen n × Bool} (h : D.Edge s i z j p) (h' : D.Edge s i z k q) :
    j = k ∧ p = q := by
  unfold Edge at h h'
  split at h
  · next ht => rw [ite_eq_left ht] at h'; exact h.det h'
  · next ht => rw [ite_eq_right ht] at h'; exact h.det_back h'

theorem Walk.det (h : D.Walk s i l j u) (h' : D.Walk s i l k u') :
    j = k ∧ u = u' := by
  induction h generalizing k u' with
  | nil => cases h'; exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    obtain ⟨_,_,_,e',w',rfl⟩ := cons_iff.mp h'
    obtain ⟨rfl,rfl⟩ := e.det e'
    obtain ⟨rfl,rfl⟩ := ih w'
    exact ⟨rfl,rfl⟩

theorem Parse.det (h : D.Parse ts l) (h' : D.Parse ts l') : l = l' := by
  induction h generalizing l' with
  | nil => cases h'; rfl
  | bstep _ _ ih =>
    cases h' with
    | bstep _ ht => rw [ih ht]
  | node child read _ _ _ _ tail ih ih' =>
    cases h' with
    | node child' read' _ _ _ _ tail' =>
      obtain rfl := ih child'
      rw [(read.det read').2, ih' tail']

/-- The information revealed strictly before a given height. -/
def Agrees (D D' : Data n) (j : ℕ) : Prop :=
  ∀ (s : Bool) {t : Bool} (y : Letter n t), y.height < j → D.perm s y = D'.perm s y

variable {D' : Data n}

theorem Agrees.symm (h : D.Agrees D' m) : D'.Agrees D m := fun s _ y hy => (h s y hy).symm

theorem Agrees.mono {j : ℕ} (h : D.Agrees D' m) (hj : j ≤ m) : D.Agrees D' j :=
  fun s _ y hy => h s y (lt_of_lt_of_le hy hj)

theorem Forward.agree (h : D.Forward s i g j p) (he : D.Agrees D' (m+1))
    (hg : depth g ≤ m) : D'.Forward s i g j p := by
  cases h with
  | line i j h => exact .line i j h
  | wrap => exact .wrap
  | letter y i ok =>
    rw [he s y (Nat.lt_succ_of_le hg)]
    exact .letter y i ok

theorem Edge.agree {z : Gen n × Bool} (h : D.Edge s i z j p)
    (he : D.Agrees D' (m+1)) (hg : depth z.1 ≤ m) : D'.Edge s i z j p := by
  unfold Edge at h ⊢
  split <;> split at h <;> first | exact h.agree he hg | contradiction

theorem Walk.agree (h : D.Walk s i l j u) (he : D.Agrees D' (m+1))
    (hl : Small m l) : D'.Walk s i l j u := by
  induction h with
  | nil => exact .nil _
  | cons e w ih =>
    exact .cons (e.agree he (hl _ (List.mem_cons_self ..)))
      (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))

theorem Parse.agree (h : D.Parse ts l) (he : D.Agrees D' m) (ht : maxHeight ts ≤ m) :
    D'.Parse ts l := by
  induction h with
  | nil => exact .nil
  | bstep r _ ih => exact .bstep r (ih ((le_max_right _ _).trans ht))
  | @node s cs ts v l u child read int red ne lit tail ih ih' =>
    have hc : maxHeight cs + 1 ≤ m := (le_max_left _ _).trans ht
    have hv : Small (maxHeight cs) v := child.small_iff.mpr le_rfl
    exact .node (ih (by omega)) (read.agree (he.mono hc) hv) int red ne lit
      (ih' ((le_max_right _ _).trans ht))

theorem Success.agree {t : ExcTree} (ht : D.Success t) (he : D.Agrees D' m)
    (hle : t.height ≤ m) : D'.Success t := by
  obtain ⟨l,hl⟩ := ht
  exact ⟨l,hl.agree he (by simpa)⟩

end Data
end Caprace.Schreier

import K2179.Letters
import K2179.UnitAction
import K2179.Rotations
import K2179.Perfect
import K2179.Postcompose

/-!
# Frozen letters and finite concatenation

Finite prefix replacements, fixed regular parameters, reflected tiles,
and a finite ordered list of tile actions all give admissible letters.
The conclusions describe both directions on actual binary sequences.
-/

namespace K2179.Frozen

open K2179.Sep K2179.Bridge K2179.Letters
open K2179.Rotations (Tree)
open K2179.Split (mirror reversePair mirror_mirror)

noncomputable section

/-! ## Constant families and Thompson maps -/

theorem rational_constant {g : Bits → Bits} (h : FiniteState g) :
    Transfer.Rational (fun _ => g) := by
  refine ⟨h, fun _ => ∅, fun _ => Wandering.finite_regular Set.finite_empty, ?_, ?_⟩
  · intro _ _ e
    exact (show False from e).elim
  · exact fun _ _ _ => rfl

theorem constant_admissible {f : Insert.Pair} (hv : Insert.Valid f)
    (fs : FiniteState (f false)) (dp : DensePatches (f false)) :
    Admissible (fun _ => f) := by
  have left : Function.LeftInverse (f true) (f false) := hv.undo false
  have right : Function.LeftInverse (f false) (f true) := hv.undo true
  have allF : ∀ b, FiniteState (f b) := by
    rintro (_ | _)
    · exact fs
    · exact fs.inverse left right (continuous_valid hv true)
  have allP : Insert.Patches f := by
    intro b
    apply (Postcompose.dense_iff f b).mp
    cases b with
    | false => exact dp
    | true => exact dp.inverse left right (continuous_valid hv false)
  exact ⟨Insert.const_family hv allP, fun b => rational_constant (allF b)⟩

def constant {f : Insert.Pair} (hv : Insert.Valid f)
    (fs : FiniteState (f false)) (dp : DensePatches (f false)) : Letter :=
  ⟨fun _ => f, constant_admissible hv fs dp⟩

/-- Substituting a fixed admissible parameter freezes a letter. -/
def freeze (L : Letter) {f : Insert.Pair} (hv : Insert.Valid f)
    (fs : FiniteState (f false)) (dp : DensePatches (f false)) : Letter :=
  ⟨fun _ => L.F f, L.ok.substitute (constant_admissible hv fs dp)⟩

theorem evaluate (L : Letter) {f : Insert.Pair} (hv : Insert.Valid f)
    (fs : FiniteState (f false)) (dp : DensePatches (f false)) (b : Bool) :
    FiniteState (L.F f b) ∧ DensePatches (L.F f b) := by
  let A := freeze L hv fs dp
  exact ⟨(A.ok.rational b).1, (Postcompose.dense_iff _ b).mpr (A.ok.family.patches b)⟩

theorem finite_pieces {g : Rotations.Perm} (h : Perfect.FinitePieces g) :
    FiniteState g ∧ DensePatches g := by
  obtain ⟨n, hn⟩ := h
  have ha : ∀ u : Word, n ≤ u.length → Patch g u := by
    intro u hu
    obtain ⟨v, hv⟩ := hn u hu
    exact ⟨v, fun x => by rw [front_eq, front_eq]; exact hv x⟩
  constructor
  · let short := fun (u : Word) (x : Bits) => g (front u x)
    refine ⟨_, ((List.finite_length_lt Bool n).image short).insert id, ?_⟩
    intro u
    rcases lt_or_ge u.length n with hu | hu
    · exact ⟨short u, Or.inr ⟨u, hu, rfl⟩, [], fun _ => rfl⟩
    · obtain ⟨v, hv⟩ := ha u hu
      exact ⟨id, Or.inl rfl, v, hv⟩
  · intro p
    exact ⟨List.replicate n false, ha _ (by simp)⟩

def thompsonPair {g : Rotations.Perm} (hg : g ∈ Rotations.F) : Insert.Pair :=
  Split.fromPerm ⟨g, (Perfect.good hg).inc⟩

theorem thompson_valid {g : Rotations.Perm} (hg : g ∈ Rotations.F) :
    Insert.Valid (thompsonPair hg) :=
  Split.fromPerm_valid ⟨g, (Perfect.good hg).inc⟩

def thompson {g : Rotations.Perm} (hg : g ∈ Rotations.F) : Letter :=
  constant (thompson_valid hg) (finite_pieces (Perfect.good hg).pieces).1
    (finite_pieces (Perfect.good hg).pieces).2

theorem thompson_forward {g : Rotations.Perm} (hg : g ∈ Rotations.F)
    (q : Insert.Pair) (x : Bits) : (thompson hg).F q false x = g x := rfl

theorem thompson_backward {g : Rotations.Perm} (hg : g ∈ Rotations.F)
    (q : Insert.Pair) (x : Bits) : (thompson hg).F q true x = g.symm x := rfl

/-! ## Reflection -/

def flipWord (u : Word) := u.map Bool.not

theorem mirror_front (u : Word) (x : Bits) :
    mirror (front u x) = front (flipWord u) (mirror x) := by
  rw [front_eq, front_eq]
  exact Split.mirror_put u x

@[simp] theorem flipWord_flipWord (u : Word) : flipWord (flipWord u) = u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (!(!b)) :: flipWord (flipWord u) = b :: u
    rw [Bool.not_not, ih]

theorem finite_mirror : FiniteState mirror :=
  ⟨{mirror}, Set.finite_singleton _, fun u => ⟨mirror, rfl, flipWord u, mirror_front u⟩⟩

theorem reverse_finite {g : Bits → Bits} (h : FiniteState g) :
    FiniteState (fun x => mirror (g (mirror x))) :=
  finite_mirror.comp (h.comp finite_mirror)

theorem reverse_dense {g : Bits → Bits} (h : DensePatches g) :
    DensePatches (fun x => mirror (g (mirror x))) := by
  intro u
  obtain ⟨w, v, hv⟩ := h (flipWord u)
  refine ⟨flipWord w, flipWord v, ?_⟩
  intro x
  change mirror (g (mirror (front (u ++ flipWord w) x))) = _
  rw [front_append, mirror_front, mirror_front, flipWord_flipWord, ← front_append, hv,
    mirror_front, mirror_mirror]

theorem reverse_parameter {f : Insert.Pair} (hv : Insert.Valid f)
    (fs : FiniteState (f false)) (dp : DensePatches (f false)) :
    Admissible (fun _ => reversePair f) :=
  constant_admissible (Split.reversePair_valid hv) (reverse_finite fs) (reverse_dense dp)

theorem regular_reverse {U : Code} (h : Reg U) : Reg {u | flipWord u ∈ U} := by
  let A := fun L : Code => {u | flipWord u ∈ L}
  apply (h.image A).subset
  rintro _ ⟨p, rfl⟩
  refine ⟨residual U (flipWord p), ⟨flipWord p, rfl⟩, ?_⟩
  ext u
  change flipWord p ++ flipWord u ∈ U ↔ flipWord (p ++ u) ∈ U
  simp only [flipWord, List.map_append]

/-- Reversing a variable tile also reverses the parameter's coordinates. -/
def reflect (F : Insert.Pair → Insert.Pair) (q : Insert.Pair) :=
  reversePair (F (reversePair q))

theorem reflect_rational {F : Insert.Pair → Insert.Pair} (hf : Admissible F) (b : Bool) :
    Transfer.Rational (view (reflect F) b) := by
  have h := hf.rational b
  have rev : reversePair Transfer.blank = Transfer.blank := by
    funext c x
    exact mirror_mirror x
  refine ⟨?_, fun c => {u | flipWord u ∈ Transfer.calls (view F b) c},
    fun c => regular_reverse (h.bounded.regular c), ?_, ?_⟩
  · change FiniteState (fun x => mirror (F (reversePair Transfer.blank) b (mirror x)))
    rw [rev]
    exact reverse_finite h.1
  · rintro c u ⟨v, hv⟩
    refine ⟨flipWord v, ?_⟩
    intro q x
    change mirror (F (reversePair q) b (mirror (front u x))) = _
    have hh : F (reversePair q) b (front (flipWord u) (mirror x)) =
        front v (mirror (q c x)) := by
      simpa only [view, reversePair, mirror_mirror] using hv (reversePair q) (mirror x)
    rw [mirror_front, hh, mirror_front, mirror_mirror]
  · intro x hx q
    have off : ¬ Transfer.Hit (view F b) (mirror x) := by
      rintro ⟨c, u, v, y, hu, he⟩
      refine hx ⟨c, flipWord u, mirror y, ?_, ?_⟩
      · change flipWord (flipWord u) ∈ Transfer.calls (view F b) c
        rw [flipWord_flipWord]
        exact ⟨v, hu⟩
      · rw [← mirror_front, ← he, mirror_mirror]
    change mirror (F (reversePair q) b (mirror x)) =
      mirror (F (reversePair Transfer.blank) b (mirror x))
    rw [rev]
    exact congrArg mirror (h.locality _ off (reversePair q))

theorem reflect_admissible {F : Insert.Pair → Insert.Pair} (hf : Admissible F) :
    Admissible (reflect F) := by
  refine ⟨⟨fun q hq => Split.reversePair_valid
    (hf.family.valid _ (Split.reversePair_valid hq)), Postcompose.family_calls
    (reflect_rational hf), ?_⟩, reflect_rational hf⟩
  intro b
  have rev : reversePair Insert.blank = Insert.blank := by
    funext c x
    exact mirror_mirror x
  apply (Postcompose.dense_iff _ _).mp
  change DensePatches (fun x => mirror (F (reversePair Insert.blank) b (mirror x)))
  rw [rev]
  exact reverse_dense ((Postcompose.dense_iff _ _).mpr (hf.family.patches b))

def reverse (L : Letter) : Letter := ⟨reflect L.F, reflect_admissible L.ok⟩

/-! ## Finite packing -/

variable {α : Type} [Finite α]

theorem finite_store {d : α → Word} (hd : Insert.Sep d)
    {A : α → Insert.Pair → Insert.Pair} (ha : ∀ i, Admissible (A i)) :
    Admissible (Insert.store d A) := by
  refine Overlay.readout hd id ?_ A ha
  intro i
  apply Wandering.finite_regular
  apply (Set.finite_singleton (d i)).subset
  rintro w ⟨j, he, hw⟩
  change j = i at he
  subst j
  exact hw

def collect {d : α → Word} (hd : Insert.Sep d) (L : α → Letter) : Letter :=
  ⟨Insert.store d (fun i => (L i).F), finite_store hd (fun i => (L i).ok)⟩

theorem collect_in {d : α → Word} (hd : Insert.Sep d) (L : α → Letter)
    (q : Insert.Pair) (b : Bool) (i : α) (x : Bits) :
    (collect hd L).F q b (front (d i) x) = front (d i) ((L i).F q b x) := by
  rw [front_eq, front_eq]
  exact Insert.pack_in hd (fun j => (L j).F q) b i x

theorem collect_out {d : α → Word} (hd : Insert.Sep d) (L : α → Letter)
    (q : Insert.Pair) (b : Bool) (x : Bits) (hx : ¬ Insert.Hit d x) :
    (collect hd L).F q b x = x :=
  Insert.pack_out hx (fun j => (L j).F q) b

/-! ## The initial variable inside a unit tile -/

theorem oracle_admissible : Admissible (fun q => q) := by
  have rat : ∀ b, Transfer.Rational (view (fun q => q) b) := by
    intro b
    have hc : Transfer.Call (view (fun q => q) b) b [] [] := fun _ _ => rfl
    have h : Transfer.Bounded (view (fun q => q) b) :=
      ⟨∅, Set.finite_empty, fun w => Or.inl ⟨b, [], [], w, hc, rfl⟩⟩
    exact h.rational (fun x hx => (hx ⟨b, [], [], x, hc, rfl⟩).elim)
  exact ⟨⟨fun _ h => h, Postcompose.family_calls rat, Insert.blank_patches⟩, rat⟩

def oracle : Letter := ⟨fun q => q, oracle_admissible⟩

def initial (p : Word) : Letter :=
  ⟨Letters.into p, finite_store (Letters.apart p) (A := fun _ q => q)
    (fun _ => oracle_admissible)⟩

theorem initial_in (p : Word) (q : Insert.Pair) (b : Bool) (x : Bits) :
    (initial p).F q b (front p x) = front p (q b x) := Letters.into_in p q b x

theorem initial_out (p : Word) (q : Insert.Pair) (b : Bool) (x : Bits)
    (hx : ¬ ∃ y, x = front p y) : (initial p).F q b x = x :=
  Letters.into_out p hx q b

theorem initial_letter :
    ∃ (L : Letter) (p : Word), Rotations.Interior p ∧
      (∀ q b x, L.F q b (front p x) = front p (q b x)) ∧
      (∀ q b x, (¬ ∃ y, x = front p y) → L.F q b x = x) :=
  ⟨initial [false, true], [false, true], by simp [Rotations.Interior], initial_in _, initial_out _⟩

/-! ## Ordered leaf lists -/

def leaf (t : Tree) (i : Fin t.leaves.length) : Word := t.leaves.get i

theorem leaves_sep (t : Tree) : Insert.Sep (leaf t) := by
  intro i j x y e
  rcases lt_trichotomy i j with h | h | h
  · have he : Insert.Earlier (Insert.put (leaf t i) x) (Insert.put (leaf t j) y) :=
      (Perfect.leaves_ordered t).rel_get_of_lt h x y
    rw [e] at he
    exact (Perfect.earlier_irrefl _ he).elim
  · exact h
  · have he : Insert.Earlier (Insert.put (leaf t j) y) (Insert.put (leaf t i) x) :=
      (Perfect.leaves_ordered t).rel_get_of_lt h y x
    rw [e] at he
    exact (Perfect.earlier_irrefl _ he).elim

/-- Concatenating an indexed finite list without changing the leaf addresses. -/
def concat (t : Tree) (L : Fin t.leaves.length → Letter) : Letter :=
  collect (leaves_sep t) L

theorem concat_in (t : Tree) (L : Fin t.leaves.length → Letter)
    (q : Insert.Pair) (b : Bool) (i : Fin t.leaves.length) (x : Bits) :
    (concat t L).F q b (front (leaf t i) x) = front (leaf t i) ((L i).F q b x) :=
  collect_in (leaves_sep t) L q b i x

/-- Concatenate different variable letters along the corresponding leaves
of two equal-size ordered full trees. Both directions are exact, including
for invalid parameters. -/
theorem join (t u : Tree) (e : t.leaves.length = u.leaves.length)
    (L : Fin t.leaves.length → Letter) :
    ∃ A : Letter,
      (∀ q (i : Fin t.leaves.length) x, A.F q false (front (leaf t i) x) =
        front (leaf u (i.cast e)) ((L i).F q false x)) ∧
      (∀ q (i : Fin t.leaves.length) x, A.F q true (front (leaf u (i.cast e)) x) =
        front (leaf t i) ((L i).F q true x)) := by
  obtain ⟨g, hg, hmatch⟩ := Rotations.realize t u e
  let B := (thompson hg).base
  have he (i : Fin t.leaves.length) (x : Bits) :
      B.T (front (leaf t i) x) = front (leaf u (i.cast e)) x := by
    rw [front_eq, front_eq]
    exact hmatch _ i.isLt (i.cast e).isLt x
  have ok := Postcompose.admissible_store (G := fun i => (L i).F)
    (leaves_sep t) (concat t L).ok B.T B.inc B.finite B.dense
    (fun i => ⟨_, he i⟩)
  refine ⟨⟨_, ok⟩, ?_, ?_⟩
  · intro q i x
    exact (congrArg B.T (concat_in t L q false i x)).trans (he i _)
  · intro q i x
    change (concat t L).F q true (B.T.symm (front (leaf u (i.cast e)) x)) = _
    rw [← he, B.T.symm_apply_apply, concat_in]


/-- The equivalent formulation with the labels supplied as an ordinary list. -/
theorem join_list (t u : Tree) (L : List Letter)
    (ht : t.leaves.length = L.length) (hu : u.leaves.length = L.length) :
    ∃ A : Letter,
      (∀ q (i : Fin L.length) x, A.F q false (front (leaf t (i.cast ht.symm)) x) =
        front (leaf u (i.cast hu.symm)) ((L.get i).F q false x)) ∧
      (∀ q (i : Fin L.length) x, A.F q true (front (leaf u (i.cast hu.symm)) x) =
        front (leaf t (i.cast ht.symm)) ((L.get i).F q true x)) := by
  obtain ⟨A, ha, hb⟩ := join t u (ht.trans hu.symm) (fun i => L.get (i.cast ht))
  exact ⟨A, fun q i x => ha q (i.cast ht.symm) x, fun q i x => hb q (i.cast ht.symm) x⟩

/-- The reflected Thompson permutation is again in the two-generator group. -/
theorem reverse_mem {f : Insert.Pair} (hv : Insert.Valid f)
    (h : Insert.perm hv ∈ Rotations.F) :
    Insert.perm (Split.reversePair_valid hv) ∈ Rotations.F := by
  refine Perfect.mem_of_pieces (g := Insert.perm (Split.reversePair_valid hv))
    ((Split.reversePair_valid hv).inc false) ?_
  obtain ⟨n, hn⟩ := (Perfect.good h).pieces
  refine ⟨n, ?_⟩
  intro p hp
  obtain ⟨v, hv'⟩ := hn (flipWord p) (by simpa only [flipWord, List.length_map] using hp)
  refine ⟨flipWord v, ?_⟩
  intro x
  change mirror (Insert.perm hv (mirror (Insert.put p x))) = _
  unfold flipWord at hv' ⊢
  rw [Split.mirror_put, hv' _, Split.mirror_put, mirror_mirror]

theorem reverse_eval (L : Letter) (q : Insert.Pair) :
    (reverse L).F (reversePair q) = reversePair (L.F q) := by
  have inv : reversePair (reversePair q) = q := by
    funext b x
    simp only [reversePair, mirror_mirror]
  change reversePair (L.F (reversePair (reversePair q))) = _
  rw [inv]

theorem reverse_call {L : Letter} {b c : Bool} {u v : Word}
    (h : Transfer.Call (view L.F b) c u v) :
    Transfer.Call (view (reverse L).F b) c (flipWord u) (flipWord v) := by
  intro q x
  change mirror (L.F (reversePair q) b (mirror (front (flipWord u) x))) = _
  have he : L.F (reversePair q) b (front u (mirror x)) = front v (mirror (q c x)) := by
    simpa only [view, reversePair, mirror_mirror] using h (reversePair q) (mirror x)
  rw [mirror_front, flipWord_flipWord, he, mirror_front, mirror_mirror]

#print axioms K2179.Frozen.thompson
#print axioms K2179.Frozen.evaluate
#print axioms K2179.Frozen.reflect_admissible
#print axioms K2179.Frozen.initial_letter
#print axioms K2179.Frozen.concat
#print axioms K2179.Frozen.join
#print axioms K2179.Frozen.join_list
#print axioms K2179.Frozen.reverse_mem
#print axioms K2179.Frozen.reverse_call

end
end K2179.Frozen

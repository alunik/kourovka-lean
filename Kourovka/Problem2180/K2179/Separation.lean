import Mathlib

/-!
# Uniform separation of binary request cylinders

After a common restriction, the forward and inverse maps are prefix substitutions
on each input chart. Comparability of two of the new charts then forces the
unmatched suffix into a left quotient of one of the two request languages.
Each prefix-free quotient can be avoided by a further common restriction.
-/

namespace K2179.Sep

abbrev Bits := ℕ → Bool
abbrev Word := List Bool
abbrev Code := Set Word

def push (b : Bool) (x : Bits) : Bits
  | 0 => b
  | n+1 => x n

def front : Word → Bits → Bits
  | [], x => x
  | b :: p, x => push b (front p x)

@[simp] theorem front_nil (x : Bits) : front [] x = x := rfl

theorem front_append (p q : Word) (x : Bits) :
    front (p ++ q) x = front p (front q x) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [List.cons_append, front, ih]

theorem push_inj {b c : Bool} {x y : Bits} (h : push b x = push c y) :
    b = c ∧ x = y :=
  ⟨congrFun h 0, funext fun n => congrFun h (n+1)⟩

theorem front_inj (p : Word) : Function.Injective (front p) := by
  intro x y h
  induction p with
  | nil => exact h
  | cons b p ih => exact ih (push_inj h).2

theorem front_length (p : Word) (x : Bits) : front p x p.length = x 0 := by
  induction p with
  | nil => rfl
  | cons b p ih => exact ih

theorem front_before (p : Word) (x y : Bits) {i : ℕ} (hi : i < p.length) :
    front p x i = front p y i := by
  induction p generalizing i with
  | nil => simp at hi
  | cons b p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem comparable (u v : Word) (x y : Bits) (h : front u x = front v y) :
    (∃ r, u = v ++ r) ∨ (∃ r, v = u ++ r) := by
  induction u generalizing v with
  | nil => exact Or.inr ⟨v, rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl ⟨a :: u, rfl⟩
    | cons b v =>
      obtain ⟨rfl, hh⟩ := push_inj h
      rcases ih v hh with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, congrArg (List.cons a) hr⟩
      · exact Or.inr ⟨r, congrArg (List.cons a) hr⟩

theorem prefix_eq (u v : Word) (h : ∀ x, front u x = front v x) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have bad : (!b) = b := congrFun (h (fun _ => !b)) 0
      cases b <;> cases bad
  | cons a u ih =>
    cases v with
    | nil =>
      have bad : a = (!a) := congrFun (h (fun _ => !a)) 0
      cases a <;> cases bad
    | cons b v =>
      have hab : a = b := (push_inj (h (fun _ => false))).1
      have huv := ih v (fun x => (push_inj (h x)).2)
      rw [hab, huv]

/-- A prefix-free set has pairwise disjoint distinct cylinders. -/
def Free (U : Code) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ∀ x y : Bits, front u x = front v y → u = v

def suffixCode (U : Code) (p : Word) : Code := {w | ∃ u ∈ U, w = u ++ p}
def residual (U : Code) (v : Word) : Code := {r | v ++ r ∈ U}
def Reg (U : Code) : Prop := (Set.range (residual U)).Finite

theorem Free.suffix {U : Code} (h : Free U) (p : Word) : Free (suffixCode U p) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ x y he
  rw [front_append, front_append] at he
  rw [h u hu v hv _ _ he]

theorem Free.quot {U : Code} (h : Free U) (p : Word) : Free (residual U p) := by
  intro u hu v hv x y he
  apply List.append_cancel_left (as := p)
  apply h (p ++ u) hu (p ++ v) hv x y
  rw [front_append, front_append, he]

theorem free_iff (U : Code) : Free U ↔ InformationTheory.IsPrefixFree U := by
  constructor
  · rintro h u hu v hv ⟨r, rfl⟩
    exact h u hu (u ++ r) hv _ _ (front_append u r (fun _ => false)).symm
  · intro h u hu v hv x y e
    rcases comparable u v x y e with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact (h _ hv _ hu ⟨r, hr.symm⟩).symm
    · exact h _ hu _ hv ⟨r, hr.symm⟩

/-- A quotient of U·p is the union of a quotient of U with p appended
and a subset of the finite set of suffixes of p. -/
theorem Reg.suffix {U : Code} (h : Reg U) (p : Word) : Reg (suffixCode U p) := by
  have hs : {r : Word | ∃ b, b ++ r = p}.Finite := by
    apply (List.finite_toSet p.tails).subset
    intro r hr
    exact (List.mem_tails r p).mpr hr
  let pack : Code → Code → Code := fun L A => suffixCode L p ∪ A
  apply (h.image2 pack hs.powerset).subset
  rintro _ ⟨v, rfl⟩
  let K := residual (suffixCode U p) v
  let A := K ∩ {r : Word | ∃ b, b ++ r = p}
  refine ⟨residual U v, ⟨v, rfl⟩, A, fun _ ha => ha.2, ?_⟩
  change suffixCode (residual U v) p ∪ A = K
  ext r
  constructor
  · rintro (⟨w, hw, rfl⟩ | ha)
    · exact ⟨v ++ w, hw, (List.append_assoc ..).symm⟩
    · exact ha.1
  · intro hr
    have hex : ∃ u ∈ U, v ++ r = u ++ p := hr
    obtain ⟨u, hu, hvu⟩ := hex
    rcases List.append_eq_append_iff.mp hvu with ⟨w, h₁, h₂⟩ | ⟨w, h₁, h₂⟩
    · exact Or.inl ⟨w, show v ++ w ∈ U from h₁ ▸ hu, h₂⟩
    · exact Or.inr ⟨hr, w, h₂.symm⟩

/-- Finitely many extension-stable dense requirements admit a common extension. -/
theorem refine_all {α : Type*} (S : Set α) (hs : S.Finite) (P : α → Word → Prop)
    (stable : ∀ i p q, P i p → P i (p ++ q))
    (dense : ∀ i ∈ S, ∀ p, ∃ q, P i (p ++ q)) (p : Word) :
    ∃ q, ∀ i ∈ S, P i (p ++ q) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨q, hq⟩ := ih (fun i hi => dense i (Set.mem_insert_of_mem _ hi))
    obtain ⟨r, hr⟩ := dense a (Set.mem_insert ..) (p ++ q)
    refine ⟨q ++ r, ?_⟩
    intro i hi
    rw [← List.append_assoc]
    rcases hi with rfl | hi
    · exact hr
    · exact stable i _ _ (hq i hi)

/-- The two cylinders dX and r·dX are disjoint for every nonempty r in L. -/
def Avoid (L : Code) (d : Word) : Prop :=
  ∀ r ∈ L, r ≠ [] → ∀ x y, front d x ≠ front r (front d y)

theorem Avoid.extend (L : Code) (p q : Word) (h : Avoid L p) : Avoid L (p ++ q) := by
  intro r hr hn x y
  rw [front_append, front_append]
  exact h r hr hn _ _

/-- An extra bit chosen opposite the corresponding bit of r·p breaks an overlap. -/
theorem break_period (p r : Word) (hr : r ≠ []) :
    ∃ q, ∀ x y, front (p ++ q) x ≠ front r (front (p ++ q) y) := by
  let b := front (r ++ p) (fun _ => false) p.length
  refine ⟨[!b], ?_⟩
  intro x y he
  rw [front_append, front_append p, ← front_append r p] at he
  have hh := congrFun he p.length
  rw [front_length] at hh
  have hlt : p.length < (r ++ p).length := by
    cases r with
    | nil => exact (hr rfl).elim
    | cons a r => simp
  have heq : (!b) = b := hh.trans (front_before (r ++ p) _ (fun _ => false) hlt)
  exact Bool.not_ne_self b heq

/-- In a given cylinder, either all nonempty words of L are already avoided,
or we restrict inside one such word, excluding every other word by prefix-freeness. -/
theorem Avoid.dense {L : Code} (hL : Free L) (p : Word) :
    ∃ q, Avoid L (p ++ q) := by
  by_cases ht : ∃ r ∈ L, r ≠ [] ∧ ∃ x y, front p x = front r y
  · obtain ⟨r, hr, hn, x, y, he⟩ := ht
    have common : ∃ q z : Word, p ++ q = r ++ z := by
      rcases comparable p r x y he with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨[], t, by simpa using ht⟩
      · exact ⟨t, [], by simpa using ht.symm⟩
    obtain ⟨q, z, hz⟩ := common
    obtain ⟨d, hd⟩ := break_period (p ++ q) r hn
    refine ⟨q ++ d, ?_⟩
    rw [← List.append_assoc]
    intro r' hr' _ x' y' e
    have eq : r = r' := by
      rw [front_append (p ++ q), hz, front_append] at e
      exact hL r hr r' hr' _ _ e
    exact hd x' y' (eq.symm ▸ e)
  · refine ⟨[], ?_⟩
    rw [List.append_nil]
    intro r hr hn x y he
    exact ht ⟨r, hr, hn, x, front p y, he⟩

/-- On a patch the tail is unchanged. -/
def Patch (T : Bits → Bits) (p : Word) : Prop := ∃ w, ∀ x, T (front p x) = front w x

def DensePatches (T : Bits → Bits) : Prop := ∀ p, ∃ q, Patch T (p ++ q)

/-- After consuming u, the map has written o and entered state t. -/
def Reads (T : Bits → Bits) (u o : Word) (t : Bits → Bits) : Prop :=
  ∀ x, T (front u x) = front o (t x)

/-- A finite residual presentation. Empty output is allowed. -/
def FiniteState (T : Bits → Bits) : Prop :=
  ∃ S : Set (Bits → Bits), S.Finite ∧ ∀ u, ∃ t ∈ S, ∃ o, Reads T u o t

/-- A simultaneous patch for *every* possible input word. -/
def Straight (T : Bits → Bits) (p : Word) : Prop := ∀ u, Patch T (u ++ p)

theorem Patch.extend (T : Bits → Bits) (p q : Word) (h : Patch T p) :
    Patch T (p ++ q) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w ++ q, fun x => by rw [front_append, hw, front_append]⟩

theorem Straight.extend (T : Bits → Bits) (p q : Word) (h : Straight T p) :
    Straight T (p ++ q) := by
  intro u
  rw [← List.append_assoc]
  exact Patch.extend T _ _ (h u)

/-- If the entirety of wX lies in oX, then w begins with o. -/
theorem factors (w o : Word) (t : Bits → Bits) (h : ∀ x, front w x = front o (t x)) :
    ∃ d, w = o ++ d ∧ ∀ x, t x = front d x := by
  have hwo : ∃ d, w = o ++ d := by
    rcases comparable w o _ _ (h (fun _ => false)) with h' | ⟨d, hd⟩
    · exact h'
    · cases d with
      | nil => exact ⟨[], by simpa using hd.symm⟩
      | cons b d =>
        have e := h (fun _ => !b)
        rw [hd, front_append] at e
        have bad : (!b) = b := congrFun (front_inj w e) 0
        cases b <;> cases bad
  obtain ⟨d, rfl⟩ := hwo
  refine ⟨d, rfl, fun x => front_inj o ?_⟩
  rw [← h, front_append]

/-- Dense prefix substitutions pass to every reachable state. -/
theorem Reads.dense {T t : Bits → Bits} {u o : Word} (h : Reads T u o t)
    (hd : DensePatches T) : DensePatches t := by
  intro p
  obtain ⟨q, w, hw⟩ := hd (u ++ p)
  rw [List.append_assoc] at hw
  have he : ∀ x, front w x = front o (t (front (p ++ q) x)) := by
    intro x
    rw [← hw, front_append, h _]
  obtain ⟨d, _, hd⟩ := factors w o _ he
  exact ⟨q, d, hd⟩

theorem FiniteState.straight {T : Bits → Bits} (hs : FiniteState T) (hd : DensePatches T)
    (p : Word) : ∃ q, Straight T (p ++ q) := by
  obtain ⟨S, hS, hread⟩ := hs
  let A := S ∩ {t | DensePatches t}
  have ha : A.Finite := hS.subset Set.inter_subset_left
  obtain ⟨q, hq⟩ := refine_all A ha Patch Patch.extend (fun _ h => h.2) p
  refine ⟨q, ?_⟩
  intro u
  obtain ⟨t, ht, o, ho⟩ := hread u
  obtain ⟨w, hw⟩ := hq t ⟨ht, ho.dense hd⟩
  exact ⟨o ++ w, fun x => by rw [front_append, ho _, hw, front_append]⟩

/-- Every nonempty intersection is a whole-cylinder match, including the
tail coordinates. -/
def Separated (T : Bits → Bits) (U V : Code) (p : Word) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, ∀ x y,
    T (front (u ++ p) x) = front (v ++ p) y →
      ∀ z, T (front (u ++ p) z) = front (v ++ p) z

theorem Separated.extend {T : Bits → Bits} {U V : Code} {p : Word}
    (h : Separated T U V p) (q : Word) : Separated T U V (p ++ q) := by
  intro u hu v hv x y he z
  rw [← List.append_assoc, ← List.append_assoc, front_append (u ++ p),
    front_append (v ++ p)] at he ⊢
  exact h u hu v hv _ _ he _

/-- The unmatched suffix after comparing a translated chart with a target
chart belongs to a quotient of one of the two original request languages.
The inverse patch handles the case where the translated chart is smaller. -/
theorem separated_of_avoid {T S : Bits → Bits} (hinv : Function.LeftInverse S T)
    {U V : Code} {p d : Word} (hT : Straight T p) (hS : Straight S p)
    (hU : ∀ w, Avoid (residual (suffixCode U p) w) d)
    (hV : ∀ w, Avoid (residual (suffixCode V p) w) d) :
    Separated T U V (p ++ d) := by
  intro u hu v hv x y he z
  obtain ⟨w, hw⟩ := hT u
  obtain ⟨s, hs⟩ := hS v
  rw [← List.append_assoc, ← List.append_assoc, front_append (u ++ p),
    front_append (v ++ p), hw] at he ⊢
  suffices weq : w = v ++ p by rw [weq]
  rcases comparable w (v ++ p) _ _ he with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, front_append (v ++ p)] at he
    have hu' : u ++ p = s ++ r := by
      apply prefix_eq
      intro a
      rw [← hinv (front (u ++ p) a), hw, hr, front_append, hs, front_append]
    by_cases hn : r = []
    · simpa [hn] using hr
    · have hmem : r ∈ residual (suffixCode U p) s := ⟨u, hu, hu'.symm⟩
      exact (hU s r hmem hn y x (front_inj (v ++ p) he.symm)).elim
  · rw [hr, front_append w] at he
    by_cases hn : r = []
    · simpa [hn] using hr.symm
    · have hmem : r ∈ residual (suffixCode V p) w := ⟨v, hv, hr.symm⟩
      exact (hV w r hmem hn x y (front_inj w he)).elim

theorem uniform_separation_of_states {T S : Bits → Bits} (hinv : Function.LeftInverse S T)
    (ft : FiniteState T) (dt : DensePatches T) (fs : FiniteState S) (ds : DensePatches S)
    {U V : Code} (fu : Free U) (ru : Reg U) (fv : Free V) (rv : Reg V)
    (a : Word) : ∃ q, Separated T U V (a ++ q) := by
  obtain ⟨b, hb⟩ := ft.straight dt a
  obtain ⟨c, hc⟩ := fs.straight ds (a ++ b)
  let p := (a ++ b) ++ c
  have hp : Straight T p := Straight.extend T _ _ hb
  let L := Set.range (residual (suffixCode U p)) ∪ Set.range (residual (suffixCode V p))
  have hf : L.Finite := Set.Finite.union (ru.suffix p) (rv.suffix p)
  have hl : ∀ K ∈ L, Free K := by
    rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (fu.suffix p).quot w
    · exact (fv.suffix p).quot w
  obtain ⟨d, hd⟩ := refine_all L hf Avoid Avoid.extend (fun K hk => Avoid.dense (hl K hk)) []
  have hsep : Separated T U V (p ++ d) :=
    separated_of_avoid hinv hp hc (fun w => hd _ (Or.inl ⟨w, rfl⟩))
      (fun w => hd _ (Or.inr ⟨w, rfl⟩))
  exact ⟨b ++ c ++ d, by simpa only [p, List.append_assoc] using hsep⟩

/-! ## Finite inverse residuals

At an output word v, strip the longest prefix u shared by all inverse images.
The residual g of the inverse then has both first bits in its range.
If the forward state t at u wrote o, we have v = o·d and t(g(x)) = d·x.
For a fixed t the length of d is bounded, since finitely many output bits
determine the first input bit to t. Injectivity determines g from (t,d).
-/

theorem finite_coordinate {T : Bits → Bits} (hc : Continuous T) (k : ℕ) :
    ∃ n : ℕ, ∀ x y : Bits, (∀ i < n, x i = y i) → T x k = T y k := by
  let B := {z : Bits × Bits | T z.1 k ≠ T z.2 k}
  have hB : IsCompact B := by
    have h : Continuous (fun z : Bits × Bits => (T z.1 k, T z.2 k)) := by fun_prop
    exact ((isClosed_discrete {w : Bool × Bool | w.1 ≠ w.2}).preimage h).isCompact
  let U := fun i : ℕ => {z : Bits × Bits | z.1 i ≠ z.2 i}
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    exact isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  have hcover : B ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ h
    by_contra hn
    have he : x = y := by
      funext i
      by_contra hne
      exact hn (Set.mem_iUnion.mpr ⟨i, hne⟩)
    exact h (congrArg (fun z => T z k) he)
  obtain ⟨s, hs⟩ := hB.elim_finite_subcover U hU hcover
  obtain ⟨m, hm⟩ := Finset.bddAbove s
  refine ⟨m + 1, ?_⟩
  intro x y hxy
  by_contra hn
  obtain ⟨i, hi, hne⟩ := Set.mem_iUnion₂.mp (hs (show (x,y) ∈ B from hn))
  exact hne (hxy i (Nat.lt_succ_of_le (hm hi)))

theorem strip_common (F : Bits → Bits) (hF : Function.Injective F) :
    ∃ u : Word, ∃ g : Bits → Bits, (∀ x, F x = front u (g x)) ∧ ∃ x y, g x 0 ≠ g y 0 := by
  have hne : F (fun _ => false) ≠ F (fun _ => true) := by
    intro e
    exact Bool.false_ne_true (congrFun (hF e) 0)
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
  clear hne hF
  induction n generalizing F with
  | zero => exact ⟨[], F, fun _ => rfl, _, _, hn⟩
  | succ n ih =>
    by_cases hh : ∃ x y, F x 0 ≠ F y 0
    · exact ⟨[], F, fun _ => rfl, hh⟩
    push Not at hh
    let G := fun (x : Bits) (i : ℕ) => F x (i + 1)
    obtain ⟨u, g, hu, hg⟩ := ih G hn
    refine ⟨F (fun _ => false) 0 :: u, g, ?_, hg⟩
    intro x
    funext i
    cases i with
    | zero => exact hh x _
    | succ i => exact congrFun (hu x) i

def inverseStates (t : Bits → Bits) : Set (Bits → Bits) :=
  {g | (∃ x y, g x 0 ≠ g y 0) ∧ ∃ d, ∀ x, t (g x) = front d x}

theorem Reads.injective {T t : Bits → Bits} {u o : Word} (h : Reads T u o t)
    (hinj : Function.Injective T) : Function.Injective t := by
  intro x y he
  apply front_inj u
  apply hinj
  rw [h x, h y, he]

theorem Reads.finite_inverse {T S t : Bits → Bits} {u o : Word}
    (h : Reads T u o t) (hinv : Function.LeftInverse S T) (hc : Continuous S) :
    (inverseStates t).Finite := by
  obtain ⟨n, hn⟩ := finite_coordinate hc u.length
  let C := fun d : Word => {g : Bits → Bits | ∀ x, t (g x) = front d x}
  have hC : ∀ d, (C d).Subsingleton := by
    intro d f hf g hg
    funext x
    exact h.injective hinv.injective ((hf x).trans (hg x).symm)
  apply ((List.finite_length_lt Bool n).biUnion (fun d _ => (hC d).finite)).subset
  rintro g ⟨⟨x, y, hxy⟩, d, hd⟩
  refine Set.mem_iUnion₂.mpr ⟨d, ?_, hd⟩
  change d.length < n
  by_contra! hn'
  apply hxy
  have he := hn (T (front u (g x))) (T (front u (g y))) (by
    intro i hi
    rw [h _, h _, hd, hd, ← front_append, ← front_append]
    exact front_before (o ++ d) x y (by rw [List.length_append]; omega))
  rwa [hinv _, hinv _, front_length, front_length] at he

theorem FiniteState.inverse {T S : Bits → Bits} (hT : FiniteState T)
    (hleft : Function.LeftInverse S T) (hright : Function.LeftInverse T S)
    (hc : Continuous S) : FiniteState S := by
  obtain ⟨A, ha, hread⟩ := hT
  let B := A ∩ {t | ∃ u o, Reads T u o t}
  have hb : B.Finite := ha.subset Set.inter_subset_left
  have hb' : ∀ t ∈ B, (inverseStates t).Finite := by
    rintro t ⟨_, u, o, h⟩
    exact h.finite_inverse hleft hc
  refine ⟨_, hb.biUnion hb', ?_⟩
  intro v
  obtain ⟨u, g, hg, hdiff⟩ := strip_common (fun x => S (front v x))
    (hright.injective.comp (front_inj v))
  obtain ⟨t, ht, o, ho⟩ := hread u
  have hv : ∀ x, front v x = front o (t (g x)) := by
    intro x
    exact (hright (front v x)).symm.trans ((congrArg T (hg x)).trans (ho (g x)))
  obtain ⟨d, _, hd⟩ := factors v o _ hv
  exact ⟨g, Set.mem_iUnion₂.mpr ⟨t, ⟨ht, u, o, ho⟩, hdiff, d, hd⟩, u, hg⟩

theorem split_at (x : Bits) (n : ℕ) :
    ∃ u : Word, ∃ y : Bits, u.length = n ∧ x = front u y := by
  induction n generalizing x with
  | zero => exact ⟨[], x, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, y, hu, hy⟩ := ih (fun i => x (i + 1))
    refine ⟨x 0 :: u, y, by rw [List.length_cons, hu], ?_⟩
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun hy i

theorem front_of_agree (p : Word) (x y : Bits)
    (h : ∀ i < p.length, x i = front p y i) :
    ∃ z, x = front p z := by
  induction p generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons b p ih =>
    obtain ⟨z, hz⟩ := ih (fun i => x (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨z, ?_⟩
    funext i
    cases i with
    | zero => exact h 0 (Nat.zero_lt_succ _)
    | succ i => exact congrFun hz i

/-- A patch of T whose image lies in pX gives a patch of the inverse inside pX. -/
theorem DensePatches.inverse {T S : Bits → Bits} (hd : DensePatches T)
    (hleft : Function.LeftInverse S T) (hright : Function.LeftInverse T S)
    (hc : Continuous T) : DensePatches S := by
  intro p
  let y : Bits := fun _ => false
  choose f hf using finite_coordinate hc
  obtain ⟨u, z, hu, hz⟩ := split_at (S (front p y)) ((Finset.range p.length).sup f)
  obtain ⟨q, w, hw⟩ := hd u
  have hmem : ∀ x, ∃ a, front w x = front p a := by
    intro x
    apply front_of_agree p _ y
    intro i hi
    have hbound : f i ≤ u.length := by
      rw [hu]
      exact Finset.le_sup (Finset.mem_range.mpr hi)
    have hval := hf i (front u (front q x)) (front u z)
      (fun _ hj => front_before u _ _ (lt_of_lt_of_le hj hbound))
    rwa [← front_append, hw, ← hz, hright _] at hval
  choose t ht using hmem
  obtain ⟨d, rfl, _⟩ := factors w p t ht
  refine ⟨d, u ++ q, ?_⟩
  intro x
  rw [← hw, hleft _]

/-- **Uniform separation** for one rational homeomorphism. The hypotheses
are required only of the forward map. No order hypothesis is needed. -/
theorem uniform_separation (T : Bits ≃ₜ Bits) (ft : FiniteState T) (dt : DensePatches T)
    {U V : Code} (fu : Free U) (ru : Reg U) (fv : Free V) (rv : Reg V)
    (a : Word) : ∃ q, Separated T U V (a ++ q) := by
  have l : Function.LeftInverse T.symm T := T.symm_apply_apply
  have r : Function.LeftInverse T T.symm := T.apply_symm_apply
  exact uniform_separation_of_states l ft dt (ft.inverse l r T.symm.continuous)
    (dt.inverse l r T.continuous) fu ru fv rv a

/-- A finite list of triples, allowing even infinite, regular prefix-free
sets of input and output words at each entry. -/
theorem uniform_separation_finite {ι : Type*} [Finite ι] (T : ι → Bits ≃ₜ Bits)
    (ft : ∀ i, FiniteState (T i)) (dt : ∀ i, DensePatches (T i))
    (U V : ι → Code) (fu : ∀ i, Free (U i)) (ru : ∀ i, Reg (U i))
    (fv : ∀ i, Free (V i)) (rv : ∀ i, Reg (V i)) (a : Word) :
    ∃ q, ∀ i, Separated (T i) (U i) (V i) (a ++ q) := by
  obtain ⟨q, hq⟩ := refine_all Set.univ (Set.finite_univ : (Set.univ : Set ι).Finite)
    (fun i => Separated (T i) (U i) (V i))
    (fun _ _ d h => h.extend d)
    (fun i _ => uniform_separation (T i) (ft i) (dt i) (fu i) (ru i) (fv i) (rv i)) a
  exact ⟨q, fun i => hq i (Set.mem_univ _)⟩

/-- The quotient condition is exactly regularity in mathlib. -/
theorem reg_iff (U : Code) : Reg U ↔ Language.IsRegular (T := Bool) U :=
  (Language.isRegular_iff_finite_range_leftQuotient (L := (U : Language Bool))).symm

/-- The same theorem phrased with mathlib definitions of regularity and prefix-freeness. -/
theorem uniform_separation_regular {ι : Type*} [Finite ι] (T : ι → Bits ≃ₜ Bits)
    (ft : ∀ i, FiniteState (T i)) (dt : ∀ i, DensePatches (T i))
    (U V : ι → Code) (fu : ∀ i, InformationTheory.IsPrefixFree (U i))
    (ru : ∀ i, Language.IsRegular (T := Bool) (U i))
    (fv : ∀ i, InformationTheory.IsPrefixFree (V i))
    (rv : ∀ i, Language.IsRegular (T := Bool) (V i)) (a : Word) :
    ∃ q, ∀ i, Separated (T i) (U i) (V i) (a ++ q) :=
  uniform_separation_finite T ft dt U V
    (fun i => (free_iff _).mpr (fu i)) (fun i => (reg_iff _).mpr (ru i))
    (fun i => (free_iff _).mpr (fv i)) (fun i => (reg_iff _).mpr (rv i)) a

theorem FiniteState.comp {S T : Bits → Bits} (hs : FiniteState S) (ht : FiniteState T) :
    FiniteState (S ∘ T) := by
  obtain ⟨A, ha, ha'⟩ := hs
  obtain ⟨B, hb, hb'⟩ := ht
  refine ⟨_, ha.image2 (fun s t => s ∘ t) hb, ?_⟩
  intro u
  obtain ⟨t, ht, w, hw⟩ := hb' u
  obtain ⟨s, hs, v, hv⟩ := ha' w
  refine ⟨s ∘ t, ⟨s, hs, t, ht, rfl⟩, v, ?_⟩
  intro x
  exact (congrArg S (hw x)).trans (hv (t x))

theorem DensePatches.comp {S T : Bits → Bits} (hs : DensePatches S) (ht : DensePatches T) :
    DensePatches (S ∘ T) := by
  intro u
  obtain ⟨p, w, hw⟩ := ht u
  obtain ⟨q, v, hv⟩ := hs w
  refine ⟨p ++ q, v, ?_⟩
  intro x
  rw [← List.append_assoc, front_append, Function.comp_apply, hw, ← front_append, hv]

/-- Every pair of pulled-back input charts either has disjoint images, or
agrees on every tail. The charts on the common restriction are themselves
prefix substitutions. -/
theorem align_charts {ι : Type*} [Finite ι] (P : ι → Bits ≃ₜ Bits)
    (fp : ∀ i, FiniteState (P i)) (dp : ∀ i, DensePatches (P i))
    (U : ι → Code) (fu : ∀ i, Free (U i)) (ru : ∀ i, Reg (U i)) (a : Word) :
    ∃ q, (∀ i, Straight (P i) (a ++ q)) ∧
      ∀ i j, ∀ u ∈ U i, ∀ v ∈ U j, ∀ x y,
        P i (front (u ++ (a ++ q)) x) = P j (front (v ++ (a ++ q)) y) →
          ∀ z, P i (front (u ++ (a ++ q)) z) = P j (front (v ++ (a ++ q)) z) := by
  let R := fun ij : ι × ι => (P ij.1).trans (P ij.2).symm
  have fr : ∀ ij, FiniteState (R ij) := by
    rintro ⟨i, j⟩
    exact ((fp j).inverse (S := (P j).symm) (P j).symm_apply_apply
      (P j).apply_symm_apply (P j).symm.continuous).comp (fp i)
  have dr : ∀ ij, DensePatches (R ij) := by
    rintro ⟨i, j⟩
    exact ((dp j).inverse (S := (P j).symm) (P j).symm_apply_apply
      (P j).apply_symm_apply (P j).continuous).comp (dp i)
  obtain ⟨b, hb⟩ := uniform_separation_finite R fr dr (fun ij => U ij.1) (fun ij => U ij.2)
    (fun ij => fu ij.1) (fun ij => ru ij.1) (fun ij => fu ij.2) (fun ij => ru ij.2) a
  obtain ⟨c, hc⟩ := refine_all Set.univ (Set.finite_univ : (Set.univ : Set ι).Finite)
    (fun i => Straight (P i)) (fun i => Straight.extend (P i))
    (fun i _ => (fp i).straight (dp i)) (a ++ b)
  refine ⟨b ++ c, ?_⟩
  rw [← List.append_assoc]
  refine ⟨fun i => hc i (Set.mem_univ _), ?_⟩
  intro i j u hu v hv x y he z
  have h := (hb (i,j)).extend c u hu v hv x y
  have hh := h ((P j).symm_apply_eq.mpr he) z
  exact (P j).symm_apply_eq.mp hh

/-! ## Regularity of the output request language -/

/-- Inputs mapped by an exact prefix substitution to a member of V. -/
def inputs (T : Bits → Bits) (V : Code) : Code :=
  {u | ∃ v ∈ V, ∀ x, T (front u x) = front v x}

/-- Outputs obtained from U by exact prefix substitutions. -/
def outputs (T : Bits → Bits) (U : Code) : Code :=
  {v | ∃ u ∈ U, ∀ x, T (front u x) = front v x}

theorem Reads.residual_inputs {T t : Bits → Bits} {u o : Word} (h : Reads T u o t)
    (V : Code) : residual (inputs T V) u = inputs t (residual V o) := by
  ext d
  constructor
  · rintro ⟨v, hv, hsub⟩
    have he : ∀ x, front v x = front o (t (front d x)) := by
      intro x
      rw [← hsub, front_append, h _]
    obtain ⟨r, rfl, hr⟩ := factors v o _ he
    exact ⟨r, hv, hr⟩
  · rintro ⟨r, hr, hsub⟩
    refine ⟨o ++ r, hr, ?_⟩
    intro x
    rw [front_append, h _, hsub, front_append]

theorem Reg.inputs {T : Bits → Bits} {V : Code} (hv : Reg V) (ht : FiniteState T) :
    Reg (inputs T V) := by
  obtain ⟨S, hs, hread⟩ := ht
  apply (hs.image2 K2179.Sep.inputs hv).subset
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, ht, o, ho⟩ := hread u
  exact ⟨t, ht, residual V o, ⟨o, rfl⟩, (ho.residual_inputs V).symm⟩

theorem outputs_eq_inputs (T : Bits ≃ₜ Bits) (U : Code) :
    outputs T U = inputs T.symm U := by
  ext v
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, fun x => T.symm_apply_eq.mpr (h x).symm⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, fun x => (T.symm_apply_eq.mp (h x)).symm⟩

theorem Reg.outputs {U : Code} (hu : Reg U) (T : Bits ≃ₜ Bits) (ht : FiniteState T) :
    Reg (outputs T U) := by
  rw [outputs_eq_inputs]
  exact hu.inputs (ht.inverse T.symm_apply_apply T.apply_symm_apply T.symm.continuous)

theorem Free.outputs {U : Code} (hu : Free U) {T : Bits → Bits} (ht : Function.Injective T) :
    Free (outputs T U) := by
  rintro v ⟨u, hu', hv⟩ v' ⟨w, hw, hv'⟩ x y he
  rw [← hv, ← hv'] at he
  have eq := hu u hu' w hw x y (ht he)
  apply prefix_eq
  intro z
  rw [← hv, ← hv', eq]

/-- The regular prefix-free language of pulled-back chart labels, with
an output label for every input request once p is a simultaneous patch. -/
theorem chart_labels {U : Code} (hu : Free U) (ru : Reg U) (T : Bits ≃ₜ Bits)
    (ft : FiniteState T) {p : Word} (hp : Straight T p) :
    ∃ V, Free V ∧ Reg V ∧
      (∀ u ∈ U, ∃ v ∈ V, ∀ x, T (front (u ++ p) x) = front v x) ∧
      (∀ v ∈ V, ∃ u ∈ U, ∀ x, T (front (u ++ p) x) = front v x) := by
  refine ⟨outputs T (suffixCode U p), (hu.suffix p).outputs T.injective,
    (ru.suffix p).outputs T ft, ?_, ?_⟩
  · intro u h
    obtain ⟨v, hv⟩ := hp u
    exact ⟨v, ⟨u ++ p, ⟨u, h, rfl⟩, hv⟩, hv⟩
  · rintro v ⟨_, ⟨u, h, rfl⟩, hv⟩
    exact ⟨u, h, hv⟩

/-- A finite collection of state maps with the usual one-letter transition
equations supplies a finite residual presentation, including an initial output. -/
theorem finiteState_of_letters {σ : Type*} [Finite σ] (f : σ → Bits → Bits)
    (step : ∀ s b, ∃ s' w, ∀ x, f s (push b x) = front w (f s' x))
    (initial : σ) (out : Word) : FiniteState (fun x => front out (f initial x)) := by
  refine ⟨Set.range f, Set.finite_range f, ?_⟩
  intro u
  induction u generalizing initial out with
  | nil => exact ⟨f initial, ⟨initial, rfl⟩, out, fun _ => rfl⟩
  | cons b u ih =>
    obtain ⟨s', w, hw⟩ := step initial b
    obtain ⟨t, ht, o, ho⟩ := ih s' (out ++ w)
    refine ⟨t, ht, o, ?_⟩
    intro x
    change front out (f initial (push b (front u x))) = front o (t x)
    rw [hw, ← front_append]
    exact ho x

/-- A finite set of marked points can be kept off all requests simultaneously. -/
theorem avoid_points {U : Code} (hu : Free U) {F : Set Bits} (hF : F.Finite) (a : Word) :
    ∃ q, ∀ u ∈ U, ∀ x, front (u ++ (a ++ q)) x ∉ F := by
  let tails := fun z : Bits => {x : Bits | ∃ u ∈ U, front u x = z}
  have ht : ∀ z, (tails z).Subsingleton := by
    rintro z x ⟨u, h, hx⟩ y ⟨v, k, hy⟩
    have he := hx.trans hy.symm
    have eq := hu u h v k _ _ he
    rw [← eq] at he
    exact front_inj u he
  let P := fun (z : Bits) (p : Word) => ∀ x, front p x ≠ z
  have stable : ∀ z p q, P z p → P z (p ++ q) := by
    intro z p q h x
    rw [front_append]
    exact h _
  have dense : ∀ z p, ∃ q, P z (p ++ q) := by
    intro z p
    refine ⟨[!(z p.length)], ?_⟩
    intro x h
    rw [front_append] at h
    have he := congrFun h p.length
    rw [front_length] at he
    exact Bool.not_ne_self _ he
  obtain ⟨q, hq⟩ := refine_all _ (hF.biUnion (fun z _ => (ht z).finite))
    P stable (fun z _ => dense z) a
  refine ⟨q, ?_⟩
  intro u h x hx
  rw [front_append] at hx
  exact hq _ (Set.mem_iUnion₂.mpr ⟨_, hx, u, h, rfl⟩) x rfl

#print axioms K2179.Sep.uniform_separation_regular
#print axioms K2179.Sep.align_charts
#print axioms K2179.Sep.chart_labels
#print axioms K2179.Sep.finiteState_of_letters
#print axioms K2179.Sep.avoid_points

end K2179.Sep

import Caprace.Evolution
import Caprace.Probe

/-!
# From a chain of successful parses to a prescribed trajectory

The initial block uses the history below the seed height. At each new level
the two exposed ends of that block prescribe the next input and output digit.
Reading the whole block in the independent tower must then send the prescribed
input ray to the prescribed output ray.
-/

namespace Caprace.Schreier.Data
noncomputable section
open ExcTree

variable {n R k r : ℕ} {s t : Bool} {E : Forest n R}

/-- Digits use the full set of states at an unchanged type. At a change
of type the zero state is forbidden and the other states are renumbered. -/
def project [NeZero n] (s t : Bool) (i : State n) : Fin (Probe.size n s t) := by
  cases s <;> cases t
  · exact i
  · exact Fin.cases (motive := fun _ => Fin n) 0 id i
  · exact Fin.cases (motive := fun _ => Fin n) 0 id i
  · exact i

def levelPerm (E : Forest n R) (s t : Bool) (y : Letter n s) :
    Equiv.Perm (Fin (Probe.size n s t)) :=
  (Probe.coord n s t (Probe.value E t y)).1

def nextLetter (t : Bool) (z : Signed (Letter n s × Fin (Probe.size n s t))) :
    Signed (Letter n t) := (Probe.extend t z.1.1 z.1.2,z.2)

theorem same_perm (E : Forest n R) (s : Bool) :
    E.data.perm s (t := s) = fun y => (Probe.value E s y).1 := by
  funext y
  by_cases h : y.height ≤ R
  · simp [Forest.data, Probe.value, h]
  · simp [Forest.data, Probe.value, h]
    rfl

theorem opp_perm (E : Forest n R) (h : s ≠ t) (y : Letter n s) :
    E.data.perm t y = Forest.lift (Probe.value E t y).2 := by
  by_cases hy : y.height ≤ R
  · simp [Forest.data, Probe.value, h, hy]
  · ext i
    cases i using Fin.cases <;> simp [Forest.data, Probe.value, hy]

/-- The next block is the trace of the present block, with each occurrence
extended along the positive input of its lifted edge. -/
theorem Walk.digit [NeZero n] {i j : State n} {w : Block n s} {u : Block n t}
    (h : E.data.Walk t i (embed w) j u) (hne : w ≠ []) :
    readPerm (levelPerm E s t) (flipWord w) (project s t i) = project s t j ∧
    flipWord u =
      (traceWord (levelPerm E s t) (project s t i) (flipWord w)).map (nextLetter t) := by
  by_cases hs : s = t
  · subst t
    have hh := h.trace
    rw [same_perm] at hh
    cases s
    · have ha : address (n := n) (t := false) false =
          nextLetter (n := n) (s := false) false := by
        funext z
        simp [address, nextLetter, Probe.extend]
        rfl
      rw [ha] at hh
      exact hh
    · have ha : address (n := n) (t := true) true =
          nextLetter (n := n) (s := true) true := by
        funext z
        simp [address, nextLetter, Probe.extend]
        rfl
      rw [ha] at hh
      exact hh
  · obtain ⟨hi,hj⟩ := h.nonzero hne hs
    cases i using Fin.cases with
    | zero => exact False.elim (hi rfl)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (hj rfl)
      | succ j =>
        have hh := h.trace_nonzero (fun y => (Probe.value E t y).2) (opp_perm E hs)
        cases s <;> cases t
        · contradiction
        · have ha : address (n := n) (t := false) true ∘ pushState =
              nextLetter (n := n) (s := false) true := by
            funext z
            simp [address, nextLetter, Probe.extend, pushState]
            rfl
          rw [ha] at hh
          simp only [project, Fin.cases_succ, id_eq]
          exact hh
        · have ha : address (n := n) (t := true) false ∘ pushState =
              nextLetter (n := n) (s := true) false := by
            funext z
            simp [address, nextLetter, Probe.extend, pushState]
            rfl
          rw [ha] at hh
          simp only [project, Fin.cases_succ, id_eq]
          exact hh
        · contradiction


section Reading
variable (σ : ℕ → Bool) (W : Forest n R)

/-- Address used by one occurrence in the original word after r levels. -/
def labelAt (x : Ray (Probe.width n σ) r) (a : Letter n (σ 0)) (b : Bool) :
    Letter n (σ r) :=
  Probe.branch σ a r (source b (Probe.action σ W r a) x)

/-- Read the block at a prefix of the input ray. -/
def decoded (x : Ray (Probe.width n σ) r) :
    List (Signed (Letter n (σ 0))) → List (Signed (Letter n (σ r)))
  | [] => []
  | (a,b)::w => (labelAt σ W x a b,b) ::
      decoded (oracle b (Probe.action σ W r a) x) w

@[simp] theorem decoded_zero (x : Ray (Probe.width n σ) 0)
    (w : List (Signed (Letter n (σ 0)))) : decoded σ W x w = w := by
  induction w generalizing x with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨a,b⟩
    rw [decoded,ih]
    rfl

theorem oracle_trunc (a : Letter n (σ 0)) (b : Bool) (h : r ≤ k)
    (x : Ray (Probe.width n σ) k) :
    Probe.trunc h (oracle b (Probe.action σ W k a) x) =
      oracle b (Probe.action σ W r a) (Probe.trunc h x) := by
  cases b
  · exact Probe.action_trunc σ W a h x
  · exact Probe.action_trunc_inv σ W a h x

theorem source_trunc (a : Letter n (σ 0)) (b : Bool) (h : r ≤ k)
    (x : Ray (Probe.width n σ) k) :
    Probe.trunc h (source b (Probe.action σ W k a) x) =
      source b (Probe.action σ W r a) (Probe.trunc h x) := by
  cases b
  · rfl
  · exact Probe.action_trunc_inv σ W a h x

theorem oracle_digit (a : Letter n (σ 0)) (b : Bool)
    (x : Ray (Probe.width n σ) (r+1)) :
    oracle b (Probe.action σ W (r+1) a) x (Fin.last r) =
      oracle b (levelPerm W (σ r) (σ (r+1))
        (labelAt σ W (Probe.trunc (Nat.le_succ r) x) a b)) (x (Fin.last r)) := by
  cases b
  · exact Probe.action_digit σ W a x (Fin.last r)
  · let p := Probe.action σ W (r+1) a
    let q := levelPerm W (σ r) (σ (r+1))
        (labelAt σ W (Probe.trunc (Nat.le_succ r) x) a true)
    change p.symm x (Fin.last r) = q.symm (x (Fin.last r))
    apply q.eq_symm_apply.mpr
    have hh := Probe.action_digit σ W a (p.symm x) (Fin.last r)
    rw [show Probe.action σ W (r+1) a (p.symm x) = x from p.apply_symm_apply x] at hh
    unfold Probe.table at hh
    rw [Probe.action_trunc_inv] at hh
    exact hh.symm

theorem source_digit (a : Letter n (σ 0)) (b : Bool)
    (x : Ray (Probe.width n σ) (r+1)) :
    source b (Probe.action σ W (r+1) a) x (Fin.last r) =
      source b (levelPerm W (σ r) (σ (r+1))
        (labelAt σ W (Probe.trunc (Nat.le_succ r) x) a b)) (x (Fin.last r)) := by
  cases b
  · rfl
  · exact oracle_digit σ W a true x

theorem label_next (a : Letter n (σ 0)) (b : Bool)
    (x : Ray (Probe.width n σ) (r+1)) :
    labelAt σ W x a b =
      Probe.extend (σ (r+1)) (labelAt σ W (Probe.trunc (Nat.le_succ r) x) a b)
        (source b (levelPerm W (σ r) (σ (r+1))
          (labelAt σ W (Probe.trunc (Nat.le_succ r) x) a b)) (x (Fin.last r))) := by
  unfold labelAt
  rw [Probe.branch, source_trunc, source_digit]
  rfl


theorem decoded_next (x : Ray (Probe.width n σ) (r+1)) (w : List (Signed (Letter n (σ 0)))) :
    let v := decoded σ W (Probe.trunc (Nat.le_succ r) x) w
    let p := levelPerm W (σ r) (σ (r+1))
    readPerm (Probe.action σ W (r+1)) w x (Fin.last r) = readPerm p v (x (Fin.last r)) ∧
    decoded σ W x w = (traceWord p (x (Fin.last r)) v).map (nextLetter (σ (r+1))) := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons z w ih =>
    rcases z with ⟨a,b⟩
    have hh := ih (oracle b (Probe.action σ W (r+1) a) x)
    dsimp only at hh ⊢
    rw [oracle_trunc, oracle_digit] at hh
    constructor
    · rw [readPerm, Equiv.trans_apply, decoded, readPerm, Equiv.trans_apply]
      exact hh.1
    · rw [decoded, decoded, traceWord, List.map_cons, label_next]
      exact congrArg (List.cons _) hh.2

end Reading


variable [NeZero n]

def indexedWord (M : Marked n) (s : Bool) (h : M.tag = s) : List (Signed (Letter n s)) :=
  h ▸ flipWord M.core

theorem Transfer.digit {M N : Marked n} {p : Decor} {i j : State n}
    (h : E.data.Transfer M p i j N) (hne : M.core ≠ [])
    (hs : M.tag = s) (ht : N.tag = t) :
    readPerm (levelPerm E s t) (indexedWord M s hs) (project s t i) = project s t j ∧
    indexedWord N t ht =
      (traceWord (levelPerm E s t) (project s t i) (indexedWord M s hs)).map (nextLetter t) := by
  subst s t
  exact h.walk.digit hne

/-- A sequence of valid single-level transfers gives one equality of rays. -/
theorem read_transfers (σ : ℕ → Bool) (E : Forest n R)
    (M : ℕ → Marked n) (x : Fin k → Decor) (e : Fin k → State n × State n)
    (tags : ∀ r ≤ k, (M r).tag = σ r)
    (ne : ∀ i : Fin k, (M i.val).core ≠ [])
    (steps : ∀ i : Fin k, E.data.Transfer (M i.val) (x i) (e i).1 (e i).2 (M (i.val+1))) :
    readPerm (Probe.action σ E k) (indexedWord (M 0) (σ 0) (tags 0 (Nat.zero_le _)))
        (fun i => project (σ i.val) (σ (i.val+1)) (e i).1) =
      (fun i => project (σ i.val) (σ (i.val+1)) (e i).2) := by
  let X : Ray (Probe.width n σ) k := fun i => project (σ i.val) (σ (i.val+1)) (e i).1
  let Y : Ray (Probe.width n σ) k := fun i => project (σ i.val) (σ (i.val+1)) (e i).2
  let w (r : ℕ) (hr : r ≤ k) := indexedWord (M r) (σ r) (tags r hr)
  let w₀ := w 0 (Nat.zero_le _)
  have step (i : Fin k)
      (h : decoded σ E (Probe.trunc i.isLt.le X) w₀ = w i.val i.isLt.le) :
      readPerm (Probe.action σ E (i.val+1)) w₀ (Probe.trunc (show i.val+1 ≤ k from i.isLt) X) (Fin.last i.val) = Y i ∧
      decoded σ E (Probe.trunc (show i.val+1 ≤ k from i.isLt) X) w₀ = w (i.val+1) i.isLt := by
    have hh := decoded_next σ E (r := i.val) (Probe.trunc (show i.val+1 ≤ k from i.isLt) X) w₀
    dsimp only [Probe.trunc_trunc] at hh
    rw [h] at hh
    have ht := (steps i).digit (ne i) (tags i.val i.isLt.le) (tags (i.val+1) i.isLt)
    exact ⟨hh.1.trans ht.1,hh.2.trans ht.2.symm⟩
  have hpref (r : ℕ) (hr : r ≤ k) : decoded σ E (Probe.trunc hr X) w₀ = w r hr := by
    induction r with
    | zero => exact decoded_zero σ E _ _
    | succ r ih => exact (step ⟨r,hr⟩ (ih (Nat.le_of_succ_le hr))).2
  funext i
  have hh := Probe.read_trunc σ E w₀ (show i.val+1 ≤ k from i.isLt) X
  exact (congrFun hh (Fin.last i.val)).trans (step i (hpref i.val i.isLt.le)).1


omit [NeZero n] in
theorem indexedWord_eq {A B : Marked n} (h : A = B) (e : A.tag = B.tag) :
    indexedWord A B.tag e = flipWord B.core := by
  subst A
  rfl

def tags (M : Marked n) (q : ℕ → Bool) : ℕ → Bool
  | 0 => M.tag
  | r+1 => q r

/-- The initial word and type are fixed by the seed history. For every
successful low chain of the specified types, the input and output digits of
the full word can be prescribed from the respective earlier histories. -/
theorem trajectory (D : Forest n R) (b : ExcTree) (ht : 0 < b.height)
    (π : Fin k → Forest n R → Decor) (q : ℕ → Bool) :
    let M := D.data.initial b
    let σ := tags M q
    ∃ v tgt : (i : Fin k) → Forest n R → Fin (Probe.width n σ i.val),
      ∀ E : Forest n R, E.history b.height = D.history b.height →
        let x := fun i : Fin k => π i (E.history (b.height+i.val))
        (∀ i, Low (b.height+i.val) (x i)) → (∀ i, (x i).1 = q i.val) →
        E.data.Success (chain b (List.ofFn x)) →
        readPerm (Probe.action σ E k) (flipWord M.core)
            (fun i => v i (E.history (b.height+i.val))) =
          (fun i => tgt i (E.history (b.height+i.val))) := by
  let M := D.data.initial b
  let σ := tags M q
  refine ⟨fun i F => project (σ i.val) (σ (i.val+1)) (requests b π i F).1,
          fun i F => project (σ i.val) (σ (i.val+1)) (requests b π i F).2, ?_⟩
  intro E he x low typ hs
  let N (r : ℕ) := E.data.follow b x r
  let e (i : Fin k) := requests b π i (E.history (b.height+i.val))
  have hi : N 0 = M := initial_agree (agrees_hist he)
  have hn (i : Fin k) : (N i.val).core ≠ [] :=
    (follow_valid hs ht low i.isLt.le).1.ne
  have hstep (i : Fin k) :
      E.data.Transfer (N i.val) (x i) (e i).1 (e i).2 (N (i.val+1)) :=
    step_requests (π := π) hs ht low i
  have htag (r : ℕ) (hr : r ≤ k) : (N r).tag = σ r := by
    cases r with
    | zero => exact congrArg Marked.tag hi
    | succ r => exact (hstep ⟨r,hr⟩).tag.trans (typ ⟨r,hr⟩)
  have hword : indexedWord (N 0) (σ 0) (htag 0 (Nat.zero_le _)) = flipWord M.core :=
    indexedWord_eq hi _
  have hh := read_transfers σ E N x e htag hn hstep
  rw [hword] at hh
  exact hh

end
end Caprace.Schreier.Data

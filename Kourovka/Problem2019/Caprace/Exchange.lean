import Caprace.Forest

/-!
# Exposing a predictable ray

At each level a single address and a single input of its signed permutation
are known from the strict past. Exchange the image there with a spare digit.
The old forest is recovered in height order from the new forest and the
extracted digits. This yields a finite change of variables, even when the
address selection depends on every lower level.
-/

noncomputable section
open scoped Classical

namespace Caprace.Spine
variable {n R J k d : ℕ} {w : ℕ → ℕ}

structure Request (n R d : ℕ) where
  addr : Address n R
  unused : ℕ
  coord : ForestValue n ≃ Equiv.Perm (Fin d) × Equiv.Perm (Fin unused)
  inv : Bool
  input : Fin d

namespace Request
variable (r : Request n R d)

def signed (v : ForestValue n) : Equiv.Perm (Fin d) :=
  oracle r.inv (r.coord v).1

def answer (v : ForestValue n) : Fin d := r.signed v r.input

def patch (v : ForestValue n) (x : Fin d) : ForestValue n :=
  r.coord.symm (oracle r.inv ((r.signed v).trans (Equiv.swap (r.answer v) x)), (r.coord v).2)

@[simp] theorem oracle_twice (b : Bool) (p : Equiv.Perm (Fin d)) :
    oracle b (oracle b p) = p := by cases b <;> rfl

theorem signed_patch (v : ForestValue n) (x : Fin d) :
    r.signed (r.patch v x) = (r.signed v).trans (Equiv.swap (r.answer v) x) := by
  simp only [signed, patch, Equiv.apply_symm_apply, oracle_twice]

@[simp] theorem answer_patch (v : ForestValue n) (x : Fin d) :
    r.answer (r.patch v x) = x := by
  change r.signed (r.patch v x) r.input = x
  rw [signed_patch, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

@[simp] theorem restore (v : ForestValue n) (x : Fin d) :
    r.patch (r.patch v x) (r.answer v) = v := by
  have hp : ((r.signed v).trans (Equiv.swap (r.answer v) x)).trans
      (Equiv.swap x (r.answer v)) = r.signed v := by
    rw [Equiv.swap_comm x (r.answer v)]
    ext a
    simp
  apply r.coord.injective
  rw [patch, Equiv.apply_symm_apply, signed_patch, answer_patch, hp]
  simp only [signed, patch, Equiv.apply_symm_apply, oracle_twice]

end Request

structure Plan (n R J : ℕ) (w : ℕ → ℕ) (k : ℕ) where
  item : (i : Fin k) → Forest n R → Request n R (w i.val)
  level : ∀ i W, (item i W).addr.height = J + i.val
  past : ∀ i W W', W.history (J + i.val) = W'.history (J + i.val) → item i W = item i W'

namespace Plan
variable (P : Plan n R J w k)

def output (W : Forest n R) : Ray w k :=
  fun i => (P.item i W).answer (W (P.item i W).addr)

def change (W : Forest n R) (y : Ray w k) : Forest n R :=
  fun a => if h : ∃ i, (P.item i W).addr = a then
    (P.item h.choose W).patch (W a) (y h.choose)
    else W a

theorem unique (i j : Fin k) (W : Forest n R)
    (h : (P.item i W).addr = (P.item j W).addr) : i = j := by
  have he := congrArg Address.height h
  rw [P.level, P.level] at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem change_at (i : Fin k) (W : Forest n R) (y : Ray w k) :
    P.change W y (P.item i W).addr =
      (P.item i W).patch (W (P.item i W).addr) (y i) := by
  have h : ∃ j, (P.item j W).addr = (P.item i W).addr := ⟨i,rfl⟩
  rw [change, dite_eq_left h, P.unique _ _ W h.choose_spec]

structure Linked (W E : Forest n R) (x : Ray w k) : Prop where
  output_eq : P.output W = x
  edited : ∀ i, W (P.item i W).addr = (P.item i W).patch (E (P.item i W).addr) (x i)
  other : ∀ a, (∀ i, (P.item i W).addr ≠ a) → W a = E a

theorem linked (W : Forest n R) (y : Ray w k) : P.Linked W (P.change W y) (P.output W) where
  output_eq := rfl
  edited i := by rw [P.change_at, output, Request.restore]
  other a ha := by rw [change, dite_eq_right (not_exists.mpr ha)]

variable {P} {W W' E : Forest n R} {x x' : Ray w k}

theorem Linked.sparse (h : P.Linked W E x) : Forest.Sparse W E := by
  intro a b ha hb hab
  obtain ⟨i,rfl⟩ := not_forall_not.mp (mt (h.other a) ha)
  obtain ⟨j,rfl⟩ := not_forall_not.mp (mt (h.other b) hb)
  rw [P.level, P.level] at hab
  rw [show i = j from Fin.ext (Nat.add_left_cancel hab)]

theorem Linked.before (h : P.Linked W E x) : W.history J = E.history J := by
  apply Forest.history_eq_iff.mpr
  intro a ha
  apply h.other
  intro i hi
  rw [← hi,P.level] at ha
  omega

/-- With a fixed reference forest, earlier independent digits determine
the entire earlier actual forest. -/
theorem Linked.history (h : P.Linked W E x) (h' : P.Linked W' E x') (t : ℕ)
    (hx : ∀ i : Fin k, J+i.val < t → x i = x' i) : W.history t = W'.history t := by
  induction t with
  | zero =>
    apply Forest.history_eq_iff.mpr
    intro _ ha
    omega
  | succ t ih =>
    have ht := ih (fun i hi => hx i (by omega))
    apply Forest.history_eq_iff.mpr
    intro a ha
    have hi (i : Fin k) (he : (P.item i W).addr = a ∨ (P.item i W').addr = a) :
        J+i.val ≤ t := by
      rcases he with he | he <;> rw [← he,P.level] at ha <;> omega
    by_cases he : ∃ i, (P.item i W).addr = a
    · obtain ⟨i,rfl⟩ := he
      have hle := hi i (Or.inl rfl)
      have hr := P.past i W W' (Forest.history_eq_of_le ht hle)
      rw [h.edited, hr, h'.edited, hx i (by omega)]
    · rw [h.other a (not_exists.mp he)]
      symm
      apply h'.other
      intro i hi'
      have hle := hi i (Or.inr hi')
      exact he ⟨i,(congrArg Request.addr (P.past i W W' (Forest.history_eq_of_le ht hle))).trans hi'⟩

theorem Linked.current (h : P.Linked W E x) (h' : P.Linked W' E x') (i : Fin k)
    (hx : ∀ j < i, x j = x' j) :
    W.history (J+i.val) = W'.history (J+i.val) :=
  h.history h' _ (fun j hj => hx j (Nat.lt_of_add_lt_add_left hj))

theorem Linked.unique (h : P.Linked W E x) (h' : P.Linked W' E x) : W = W' := by
  have he := h.history h' (R+1) (fun _ _ => rfl)
  simpa only [Forest.history_full _ (Nat.lt_succ_self R)] using he

variable (P)

def exchange (z : Forest n R × Ray w k) : Forest n R × Ray w k :=
  (P.change z.1 z.2, P.output z.1)

theorem exchange_injective : Function.Injective P.exchange := by
  rintro ⟨W,y⟩ ⟨W',y'⟩ he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  have h' := P.linked W' y'
  rw [← he₁,← he₂] at h'
  have hw := (P.linked W y).unique h'
  subst W'
  have hy : y = y' := by
    funext i
    have he' := congrFun he₁ (P.item i W).addr
    rw [P.change_at,P.change_at] at he'
    simpa only [Request.answer_patch] using congrArg (P.item i W).answer he'
  rw [hy]

/-- The prefix event B can be arbitrary on levels strictly below J. -/
theorem probability [Nonempty (Ray w k)] (A B : Forest n R → Prop) {b : ℝ}
    (hpast : ∀ W E, A W → W.history J = E.history J → B E)
    (htest : ∀ E, B E → uProb (fun x => ∃ W, P.Linked W E x ∧ A W) ≤ b) :
    uProb A ≤ uProb B * b := by
  refine le_trans ?_ (uProb_gate_le B (fun E x => ∃ W, P.Linked W E x ∧ A W) htest)
  rw [← uProb_first (R := Ray w k) A]
  apply uProb_injOn P.exchange
  · rintro ⟨W,y⟩ hw
    exact ⟨hpast W _ hw (P.linked W y).before,W,P.linked W y,hw⟩
  · exact fun _ _ _ _ he => P.exchange_injective he

end Plan
end Caprace.Spine

import K1352.SCIdentities

namespace K1352

variable {X Y I A : Type} {S : Sig} {T : I → Theory} {d : ℕ}

/-- Ordinary positive powers in an abelian group. -/
theorem sc_pow_add [AddCommGroup A] (x : A) (d : ℕ) :
    pow1 (· + ·) x d = (d+1) • x := by
  induction d with
  | zero => exact (one_nsmul x).symm
  | succ d ih => rw [pow1, ih, succ_nsmul x (d + 1)]

theorem Law.power_eq {s : X → X → X} (h : Law s d) (x y : X) :
    pow1 s x d = pow1 s y d := by
  exact ((h.kill y _).symm.trans (h.comm _ _)).trans (h.kill x _)

/-- The point merely provides an argument for an equational constant. -/
@[instance_reducible] def Law.asGroup {s : X → X → X} (h : Law s d)
    (hd : 0 < d) (x₀ : X) : AddCommGroup X :=
  let _ : Add X := ⟨s⟩
  let _ : Zero X := ⟨pow1 s x₀ d⟩
  let _ : Neg X := ⟨fun x => pow1 s x (d-1)⟩
  { add_comm := h.comm
    add_assoc := h.assoc
    zero_add := h.kill x₀
    add_zero := fun x => (h.comm _ _).trans (h.kill x₀ x)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun x => by
      change pow1 s x (d - 1 + 1) = pow1 s x₀ d
      rw [Nat.sub_add_cancel hd]
      exact h.power_eq x x₀ }

namespace GroupWord

def repeatFirst : ℕ → GroupWord ℕ
  | 0 => .var 0
  | k+1 => .plus (repeatFirst k) (.var 0)

theorem eval_repeatFirst (s : X → X → X) (n : X → X) (v : ℕ → X) (d : ℕ) :
    (repeatFirst d).eval s n v = pow1 s (v 0) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [repeatFirst, eval, ih, eval, pow1]

end GroupWord

/-- Substitute terms simultaneously for the two inputs of a binary term. -/
def scSub (t : Tm S Bool) (l r : Tm S Y) : Tm S Y :=
  match t with
  | .var b => if b then r else l
  | .app i ts => .app i (fun j => scSub (ts j) l r)

theorem scSub_eval (t : Tm S Bool) (l r : Tm S Y) (f : Ops S X) (v : Y → X) :
    (scSub t l r).eval f v = bin t f (l.eval f v) (r.eval f v) := by
  induction t with
  | var b => cases b <;> rfl
  | app i ts ih =>
    simp only [scSub, Tm.eval, ih]
    rfl

def scPowerTerm (t : Tm S Bool) : ℕ → Tm S Unit
  | 0 => .var ()
  | k+1 => scSub t (scPowerTerm t k) (.var ())

theorem scPowerTerm_eval (t : Tm S Bool) (k : ℕ) (f : Ops S X) (x : X) :
    (scPowerTerm t k).eval f (fun _ => x) = pow1 (bin t f) x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scPowerTerm, scSub_eval, ih, Tm.eval, pow1]

/-- Applying an interpretation to three particular group identities yields
the finite binary condition. -/
theorem InterpretsGroup.joint [AddCommGroup A] (h : InterpretsGroup A T)
    (he : AddMonoid.exponent A = d+1) : JointLaw T d := by
  obtain ⟨t,u,hu⟩ := h
  refine ⟨t, ?_⟩
  intro X M
  constructor
  · intro x y
    exact hu (.plus (.var 0) (.var 1)) (.plus (.var 1) (.var 0))
      (fun v => add_comm (v 0) (v 1)) X M (fun j => if j = 0 then x else y)
  · intro x y z
    exact hu (.plus (.plus (.var 0) (.var 1)) (.var 2))
      (.plus (.var 0) (.plus (.var 1) (.var 2)))
      (fun v => add_assoc (v 0) (v 1) (v 2)) X M
      (fun j => if j = 0 then x else if j = 1 then y else z)
  · intro x y
    have hkill : ∀ v : ℕ → A,
        (GroupWord.plus (.repeatFirst d) (.var 1)).eval (· + ·) (-·) v =
          (GroupWord.var 1).eval (· + ·) (-·) v := by
      intro v
      simp only [GroupWord.eval, GroupWord.eval_repeatFirst, sc_pow_add, ← he,
          AddMonoid.exponent_nsmul_eq_zero, zero_add]
    have hxy := hu _ _ hkill X M (fun j => if j = 0 then x else y)
    dsimp only at hxy
    simp only [GroupWord.eval, GroupWord.eval_repeatFirst] at hxy
    exact hxy

/-- The same inverse term works in every model. The full set of group
identities transfers by the coefficient calculation in SCIdentities. -/
theorem JointLaw.interprets [AddCommGroup A] (h : JointLaw T d)
    (he : AddMonoid.exponent A = d+1) (hd : 0 < d) : InterpretsGroup A T := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t, scPowerTerm t (d-1), ?_⟩
  intro l r hlr X M v
  let _ : AddCommGroup X := (ht X M).asGroup hd (v 0)
  have hx : ∀ x : X, AddMonoid.exponent A • x = 0 := by
    intro x
    rw [he, ← sc_pow_add]
    exact (ht X M).power_eq x (v 0)
  dsimp only
  simp only [scPowerTerm_eval]
  exact GroupWord.transfer hx l r hlr v

end K1352

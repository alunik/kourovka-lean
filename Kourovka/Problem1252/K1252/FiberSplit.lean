import K1252.FiberTree

/-!
Explicit holonomy substitutions and the exact relation between a reverse identity
on holonomies and on the original edge labels.
-/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D : Type} [LinearOrder D] {ι κ G : Type}

def replace (u : ι → Term κ) : Term ι → Term κ
  | .var i => u i
  | .one => .one
  | .mul s t => .mul (replace u s) (replace u t)
  | .inv s => .inv (replace u s)
  | .sup s t => .sup (replace u s) (replace u t)
  | .inf s t => .inf (replace u s) (replace u t)

@[simp] theorem eval_replace [Group G] [Lattice G] (u : ι → Term κ) (t : Term ι) (x : κ → G) :
    (replace u t).eval x = t.eval (run u x) := by
  induction t <;> simp_all only [replace, Term.eval, run]

namespace Tree

variable {X : ι → Perm D} {Y : κ → Perm D} {p : D} (R : Tree X p) (U : Tree Y p)

theorem exists_pathTerm (v : D) : ∃ t : Term (D × ι),
    ∀ {L : Type} [Group L] [Lattice L] (a : D × ι → L), t.eval a = R.transport a v := by
  refine R.connected (fun w => ∃ t : Term (D × ι),
    ∀ {L : Type} [Group L] [Lattice L] (a : D × ι → L), t.eval a = R.transport a w)
      ?_ ?_ v
  · refine ⟨.one, ?_⟩
    intro L _ _ a
    exact (R.transport_root _).symm
  · intro e he
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨.mul t (.var e), ?_⟩
      intro L _ _ a
      simp only [Term.eval, ht, R.transport_edge a (e := e) he]
    · rintro ⟨t,ht⟩
      refine ⟨.mul t (.inv (.var e)), ?_⟩
      intro L _ _ a
      simp only [Term.eval, ht, R.transport_edge a (e := e) he, mul_inv_cancel_right]

def pathTerm (v : D) : Term (D × ι) := (R.exists_pathTerm v).choose

open Classical in
def extendTerm (e : D × ι) : Term R.Basis :=
  if h : R.OnTree e then .one else .var ⟨e,h⟩

def holTerm (e : R.Basis) : Term (D × ι) :=
  .mul (.mul (R.pathTerm e.val.1) (.var e.val)) (.inv (R.pathTerm (dst X e.val)))

/-- Input basis labels, then edge substitution, then output loop products. -/
def induced (T : κ → Term ι) : U.Basis → Term R.Basis :=
  fun j => replace R.extendTerm (replace (deriv X T) (U.holTerm j))

variable [Group G] [Lattice G]

@[simp] theorem eval_pathTerm (a : D × ι → G) (v : D) :
    (R.pathTerm v).eval a = R.transport a v := (R.exists_pathTerm v).choose_spec a

@[simp] theorem run_extendTerm (A : R.Basis → G) : run R.extendTerm A = R.extend A := by
  funext e
  simp only [run, extendTerm, extend]
  split_ifs <;> rfl

@[simp] theorem run_holTerm (a : D × ι → G) : run R.holTerm a = R.hol a := by
  funext e
  simp only [run, holTerm, Term.eval, eval_pathTerm, hol]

theorem run_induced (T : κ → Term ι) (A : R.Basis → G) :
    run (R.induced U T) A = U.hol (run (deriv X T) (R.extend A)) := by
  rw [← U.run_holTerm]
  funext j
  change (replace R.extendTerm (replace (deriv X T) (U.holTerm j))).eval A = _
  rw [eval_replace, eval_replace, R.run_extendTerm]

variable [MulLeftMono G] [MulRightMono G]

theorem run_hol {T : κ → Term ι} (hY : run T X = Y) (a : D × ι → G) :
    run (R.induced U T) (R.hol a) = U.hol (run (deriv X T) a) := by
  rw [run_induced, R.normalize, run_gauge, hY]
  exact U.hol_gauge _ (by simp)

theorem split_induced {T : κ → Term ι} {S : ι → Term κ} (h : Split T S)
    (hY : run T X = Y) : Split (R.induced U T) (U.induced R S) := by
  intro L _ _ _ _ A
  have hX : run S Y = X := by rw [← hY, h X]
  have hs : Split (deriv X T) (deriv Y S) := by rw [← hY]; exact split_deriv h X
  rw [R.run_induced U, U.run_hol R hX, hs _, R.hol_extend]

/-- Information on based loops suffices to recover the reverse identity on every
edge: after applying S a remaining based change of coordinates fixes a labeling. -/
theorem reverse_iff {T : κ → Term ι} {S : ι → Term κ} (h : Split T S)
    (hY : run T X = Y) (b : D × κ → G) :
    run (R.induced U T) (run (U.induced R S) (U.hol b)) = U.hol b ↔
      run (deriv X T) (run (deriv Y S) b) = b := by
  have hX : run S Y = X := by rw [← hY, h X]
  have hs : Split (deriv X T) (deriv Y S) := by rw [← hY]; exact split_deriv h X
  rw [U.run_hol R hX, R.run_hol U hY]
  constructor
  · intro eq
    obtain ⟨c,hc,hb⟩ := (U.hol_eq_iff _ _).mp eq.symm
    have hk := congrArg (run (deriv Y S)) hb
    rw [hs _, run_gauge, hX] at hk
    have h1 := R.gauge_free _ hc hk.symm
    rwa [h1, gauge_one] at hb
  · intro eq
    rw [eq]

end Tree
end K1252.Fiber

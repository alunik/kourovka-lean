import K1252.FiberTerms
import K1252.PeriodicBase

/-! Reverse identities for unrestricted wreath products with the integers. -/
set_option autoImplicit false
noncomputable section
namespace K1252
open Filter K1252.Fiber
namespace Periodic
variable {ι κ G : Type}

def periodic (N : ℕ) (X : ι → Perm ℤ) (T : κ → Term ι) : Window N × κ → Term (Window N × ι) :=
  fun e => reindex (project N) (deriv X T (centre N e.1, e.2))

variable [Group G] [Lattice G]

theorem edge_periodic (N : ℕ) (X : ι → Perm ℤ) (t : Term ι) (a : Window N × ι → G)
    {x y : ℤ} (h : index N x = index N y) :
    (edgeTerm X t x).eval (expand N a) = (edgeTerm X t y).eval (expand N a) := by
  induction t generalizing x y with
  | var i => simp only [edgeTerm, Term.eval, expand, Function.comp_apply, project, h]
  | one => rfl
  | mul s t hs ht =>
    simp only [edgeTerm, Term.eval, hs h, ht (index_act N h (s.eval X))]
  | inv s hs =>
    simp only [edgeTerm, Term.eval, hs (index_act N h (s.eval X)⁻¹)]
  | sup s t hs ht =>
    simp only [edgeTerm, act_add x, act_add y, add_lt_add_iff_left]
    split_ifs <;> simp only [Term.eval, hs h, ht h]
  | inf s t hs ht =>
    simp only [edgeTerm, act_add x, act_add y, add_lt_add_iff_left]
    split_ifs <;> simp only [Term.eval, hs h, ht h]

theorem run_expand (N : ℕ) (X : ι → Perm ℤ) (T : κ → Term ι) (a : Window N × ι → G) :
    run (deriv X T) (expand N a) = expand N (run (periodic N X T) a) := by
  funext e
  change (edgeTerm X (T e.2) e.1).eval (expand N a) =
    (reindex (project N) (edgeTerm X (T e.2) (centre N (index N e.1)))).eval a
  rw [eval_reindex]
  exact edge_periodic N X _ a (index_centre N (index N e.1)).symm

theorem split_periodic (N : ℕ) {T : κ → Term ι} {S : ι → Term κ} (h : Split T S)
    (X : ι → Perm ℤ) :
    Split (periodic N X T) (periodic N (run T X) S) := by
  intro A _ _ _ _ a
  apply expand_injective N
  rw [← run_expand, ← run_expand, split_deriv h X _]


variable [Finite ι] {T S : ι → Term ι} {P : G → Prop}

theorem reverse_periodic (hP : ReverseOn P) (h : Split T S) (X : ι → Perm ℤ)
    (N : ℕ) (a : Window N × ι → G) (ha : ∀ e, P (a e)) :
    run (deriv X T) (run (deriv (run T X) S) (expand N a)) = expand N a := by
  rw [run_expand, run_expand, hP (split_periodic N h X) a ha]

/-- Take the two substitutions in sequence, copying a sufficiently large finite
piece of any labelling into a periodic one. -/
theorem reverse_deriv (hP : ReverseOn P) (h : Split T S) (X : ι → Perm ℤ)
    (a : ℤ × ι → G) (ha : ∀ e, P (a e)) :
    run (deriv X T) (run (deriv (run T X) S) a) = a := by
  let a' := fun N => expand N (restrict N a)
  have h₁ := run_eventually (deriv (run T X) S) a' a (agree_eventually a)
  have h₂ := run_eventually (deriv X T)
    (fun N => run (deriv (run T X) S) (a' N)) (run (deriv (run T X) S) a) h₁
  funext e
  obtain ⟨N, hN, he⟩ := ((h₂ e).and (agree_eventually a e)).exists
  have hr := reverse_periodic hP h X N (restrict N a)
    (fun f => ha (centre N f.1, f.2))
  exact hN.symm.trans ((congrFun hr e).trans he)

theorem reverse_labels (hP : ReverseOn P) (h : Split T S) (Y : ι → Perm ℤ)
    (a : ℤ × ι → G) (ha : ∀ e, P (a e)) :
    run (deriv (run S Y) T) (run (deriv Y S) a) = a := by
  have hr := reverse_deriv hP h (run S Y) a ha
  rw [base_reverse h Y] at hr
  exact hr

end Periodic

open Periodic

theorem ReverseOn.wreath {G : Type} [Group G] [Lattice G] {P : G → Prop} (hP : ReverseOn P) :
    ReverseOn (fun g : Wreath ℤ G => ∀ z, P (g.label z)) := by
  intro ι _ T S h y hy
  let Y := fun i => (y i).base
  let a := fun e : ℤ × ι => (y e.2).label e.1
  have ha : ∀ e, P (a e) := fun e => hy e.2 e.1
  change run T (run S (lift Y a)) = lift Y a
  rw [run_lift, run_lift, base_reverse h Y, reverse_labels hP h Y a ha]

theorem ReverseOn.allWreath {G : Type} [Group G] [Lattice G]
    (hG : ReverseOn (fun _ : G => True)) : ReverseOn (fun _ : Wreath ℤ G => True) := by
  intro ι _ T S h y _
  exact hG.wreath h y (fun _ _ => trivial)

#print axioms ReverseOn.wreath
#print axioms ReverseOn.allWreath

end K1252



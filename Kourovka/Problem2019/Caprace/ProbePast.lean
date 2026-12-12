import Caprace.ProbeBound

/-!
# Stability of the exposed addresses

On a previously queried ray every used coordinate is fixed. On the current
ray only the digits before a specified cutoff are fixed. Projecting its
trace to this cutoff preserves all the earlier tests for address reuse.
-/

set_option autoImplicit false
noncomputable section
namespace Caprace.Probe.Query

variable {I : Type*} {n R k t m : ℕ} {σ : ℕ → Bool}
variable (Q : Query I n R k σ)

private theorem projected_trace (h : t ≤ k) (D : Forest n R)
    (x : Ray (width n σ) k) (u : List (Signed I)) :
    (traceWord (Q.law D) x u).map (splitLabel (trunc h)) =
      traceWord (fun a => action σ D t (Q.root a)) (trunc h x) u := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i,b⟩ := a
    rw [traceWord,List.map_cons,ih,traceWord]
    cases b <;> simp [splitLabel,atVertex,source,oracle,law,action_trunc,action_trunc_inv]

private theorem projected_agree (h : t ≤ k) (u : List (Signed I))
    (D D' : Forest n R) (x : Ray (width n σ) k)
    (ha : ∀ i : Fin k, i.val < t → ∀ a, Q.visited u D x i a → D' a = D a) :
    (traceWord (Q.law D') x u).map (splitLabel (trunc h)) =
      (traceWord (Q.law D) x u).map (splitLabel (trunc h)) := by
  rw [Q.projected_trace,Q.projected_trace]
  let p (F : Forest n R) (a : I) := action σ F t (Q.root a)
  refine (trace_agree (p D) (p D') (trunc h x) u ?_).2
  intro v hv
  change v ∈ traceWord (fun a => action σ D t (Q.root a)) (trunc h x) u at hv
  rw [← Q.projected_trace h] at hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  change action σ D' t (Q.root w.1.1) (trunc h w.1.2) =
    action σ D t (Q.root w.1.1) (trunc h w.1.2)
  rw [← action_trunc,← action_trunc]
  funext i
  let j : Fin k := ⟨i.val,i.isLt.trans_le h⟩
  change Q.law D' w.1.1 w.1.2 j = Q.law D w.1.1 w.1.2 j
  rw [Q.digit D' w j,Q.digit D w j,ha j i.isLt _ ⟨w,hw,rfl⟩]

theorem past_unchanged (h : t ≤ k) (u : List (Signed I))
    (r : Fin m → Ray (width n σ) k) (D D' : Forest n R) (x : Ray (width n σ) k)
    (ha : ∀ a, Q.past u r D x t a → D' a = D a) :
    (∀ j, readPerm (Q.law D') u (r j) = readPerm (Q.law D) u (r j)) ∧
    ((traceWord (Q.law D') x u).map (splitLabel (trunc h)) =
      (traceWord (Q.law D) x u).map (splitLabel (trunc h))) ∧
    ∀ b < t, Q.stale u r b (D,x) → Q.stale u r b (D',x) := by
  have hprev (j : Fin m) :
      readPerm (Q.law D') u (r j) = readPerm (Q.law D) u (r j) ∧
      traceWord (Q.law D') (r j) u = traceWord (Q.law D) (r j) u := by
    apply trace_agree
    intro v hv
    funext i
    rw [Q.digit D' v i,Q.digit D v i,ha _ (Or.inl ⟨j,i,v,hv,rfl⟩)]
  have hp := Q.projected_agree h u D D' x (fun i hi a hv => ha a (Or.inr ⟨i,hi,hv⟩))
  have hvisit (i : Fin k) (hi : i.val < t) (a : Address n R) :
      Q.visited u D x i a → Q.visited u D' x i a := by
    rintro ⟨v,hv,rfl⟩
    have hs := List.mem_map_of_mem (f := splitLabel (trunc h)) hv
    rw [← hp] at hs
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hs
    refine ⟨w,hw,?_⟩
    exact congrArg (fun z : Signed (I × Ray (width n σ) t) =>
      Q.label i (z.1.1,trunc hi.le z.1.2)) he
  refine ⟨fun j => (hprev j).1,hp,?_⟩
  rintro b hb ⟨i,rfl,a,hv,hs⟩
  refine ⟨i,rfl,a,hvisit i hb a hv,?_⟩
  rcases hs with ⟨j,l,v,hv',he⟩ | ⟨l,hl,hv'⟩
  · refine Or.inl ⟨j,l,v,?_,he⟩
    rw [(hprev j).2]
    exact hv'
  · exact Or.inr ⟨l,hl,hvisit l (hl.trans hb) a hv'⟩

end Caprace.Probe.Query

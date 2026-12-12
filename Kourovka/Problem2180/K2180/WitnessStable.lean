import K2180.WitnessLift

/-! A change to the free terminal preserves the entire readout. -/
noncomputable section
namespace K2180.Witness
open Set History Local Recursion
open K2179.Localized (Site)

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r}
  {M : Transport.Markers P} {F : Windows.Partition P.V (4*M.working)}
  {κ : Type} {d : ℕ} {a a' : P.U.T → Record κ (Option (Fin 3))}
  {I I' O O' : P.U.T → Chart} {s t : Tuple d} {c : Code F.ι d} {Y Y' : Chart} {L : Cover}

theorem same_combine {τ : Type} (l : List τ) {k : τ → Word d}
    (hk : ∀ j, eval t (k j) = eval s (k j)) :
    eval t (Transport.combine k l) = eval s (Transport.combine k l) := by
  induction l with
  | nil => simp [Transport.combine,eval]
  | cons i l ih =>
    have e : Transport.combine k (i::l) = k i ++ Transport.combine k l := by simp [Transport.combine]
    rw [e,History.append,History.append,hk,ih]

theorem same_join {τ : Type} {T : τ → Set Site} (Q : Transport.Assignment T)
    (w : τ → Fin 3 → Word d) (hw : ∀ j i, eval t (w j i) = eval s (w j i)) :
    eval t (Q.join w) = eval s (Q.join w) := by
  have phase (i : Fin 3) : eval t (Q.phase w i) = eval s (Q.phase w i) :=
    same_combine (k := fun j => w j i) Q.order (fun j => hw j i)
  rw [Transport.Assignment.join,History.append,History.append,History.append,History.append,
    phase,phase,phase]

theorem Held.stable {w : Word d} (h : Held M F c s I a)
    (hi : Separated I) (ho : Separated O) (good : ∀ x, (a x).Good)
    (hw : Access.Reads (eval s w) I O (fun x => (a x).q))
    (p : P.U.T → Option (Fin 3) → Line)
    (hw' : Access.Reads (eval t w) I O (fun x => ((a x).assign (p x)).q))
    (same : c.Same s t) (hp : ∀ x i, p x (some i) = (a x).p (some i)) :
    eval t (read M F c w) = eval s (read M F c w) := by
  unfold read
  apply same_join
  intro j i
  rw [Access.eval_repair,Access.eval_repair,same.input,same.output,same.transfer]
  exact Access.fixed_held (α := fun _ => κ) (β := fun _ => Option (Fin 3))
    (A := fun x => a (index M F j x)) (index_sep M F hi j) (index_sep M F ho j)
    (fun _ => some i) (fun x => good (index M F j x)) (fun x => p (index M F j x))
    (fun x => hw (index M F j x)) (fun x => hw' (index M F j x))
    (fun x => hp (index M F j x) i) (h j i) _ _

#print axioms Held.stable
end K2180.Witness

import K2180.WitnessReady

/-! Enlarge all terminal coordinates coherently. The support condition
for input shifts alone can subsequently be propagated through changes. -/
noncomputable section
namespace K2180.Witness
open Set History Local Recursion

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r}
  {M : Transport.Markers P} {F : Windows.Partition P.V (4*M.working)}
  {κ : Type} {d : ℕ} {a a' : P.U.T → Record κ (Option (Fin 3))}
  {I I' O O' : P.U.T → Chart} {s t : Tuple d} {c : Code F.ι d} {Y Y' : Chart} {L : Cover}

theorem terminal_lift (ha : ∀ x, Record.Lift (a x) (a' x) L.toEnlargement)
    (hi : ∀ x, L.maps (I x) (I' x)) (j : F.ι) (i : Fin 3) (p : (F.cells j).T) :
    L.maps (terminal M F I a j i p) (terminal M F I' a' j i p) := by
  have k := L.comp (hi (index M F j p)) ((ha (index M F j p)).slots (some i))
  exact k

theorem Held.lift (h : Held M F c s I a)
    (ha : ∀ x, Record.Lift (a x) (a' x) L.toEnlargement)
    (hi : ∀ x, L.maps (I x) (I' x)) (marks : L.Marks s t) : Held M F c t I' a' :=
  fun j i => (h j i).lift (marks.eval_map (c.input j i))
    (terminal_lift (M := M) (F := F) ha hi j i) (fun p => (ha (index M F j p)).shift)
    (L.germ (marks.eval_map (c.input j i)) L.unit)

theorem Ready.lift (h : Ready M F c s I O a Y)
    (ha : ∀ x, Record.Lift (a x) (a' x) L.toEnlargement)
    (hi : ∀ x, L.maps (I x) (I' x)) (ho : ∀ x, L.maps (O x) (O' x))
    (marks : L.Marks s t) (hy : L.maps Y Y') : Ready M F c t I' O' a' Y' where
  input := h.input.lift ha hi marks
  output j i := (h.output j i).lift (marks.eval_map (c.output j i))
    (terminal_lift (M := M) (F := F) ha ho j i) (fun p => (ha (index M F j p)).shift)
    (L.germ (marks.eval_map (c.output j i)) L.unit)
  transfer j i p := by
    have e₁ := L.comp (marks.eval_map (c.transfer j i)) (L.comp (pose_map L p) hy)
    have e₂ := L.comp (terminal_lift (M := M) (F := F) ha ho j i p) (ha (index M F j p)).band
    exact Enlargement.agree e₁ e₂ (h.transfer j i p)
  spaced x := Access.shift_lift (ha x).shift (ha x).band (h.spaced x)

theorem Held.assign (h : Held M F c s I a) (p : P.U.T → Option (Fin 3) → Line)
    (same : c.Same s t) : Held M F c t I (fun x => (a x).assign (p x)) := by
  intro j i
  rw [same.input]
  exact h j i

theorem Frozen.same {A : Base.Alphabet} {code : Code F.ι A.d} {w : Word A.d}
    {m : Arena.Model A} {v : Tuple A.d} (h : Frozen (A := A) M F code w)
    (static : v ∘ Windows.staticIndex A = m.s ∘ Windows.staticIndex A)
    (e : EqOn (eval v w : Line) (eval m.s w : Line) (Transport.band m.π P.V.T Windows.unitBox)) :
    code.Same m.s v := by
  have sub (j : F.ι) : Transport.band m.π (F.cells j).T Windows.unitBox ⊆
      Transport.band m.π P.V.T Windows.unitBox := by
    rintro x ⟨p,hp,hy⟩
    exact ⟨p,F.sub j hp,hy⟩
  exact ⟨fun j i => h.input j i m v static (e.mono (sub j)),
    fun j i => h.output j i m v static (e.mono (sub j)),
    fun j i => h.transfer j i m v static (e.mono (sub j))⟩

#print axioms Ready.lift
#print axioms Held.assign
#print axioms Frozen.same
end K2180.Witness

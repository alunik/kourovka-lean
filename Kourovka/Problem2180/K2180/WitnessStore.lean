import K2180.WitnessIndex
import K2180.WitnessStable
import K2180.TransportTargets

/-! Program three regular entries per site and verify that the joint
readout realizes the chosen bounded conjugator. -/
noncomputable section
namespace K2180.Witness
open Set History Local Recursion

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r}
  {M : Transport.Markers P} {F : Windows.Partition P.V (4*M.working)}
  {κ : Type} {d : ℕ} {a a' : P.U.T → Record κ (Option (Fin 3))}
  {I I' O O' : P.U.T → Chart} {s t : Tuple d} {c : Code F.ι d} {Y Y' : Chart} {L : Cover}

theorem Ready.extract (h : Ready M F c s I O a Y)
    (hi : Separated I) (ho : Separated O) (good : ∀ x, (a x).Good)
    {f : Frame κ (Option (Fin 3))} (common : ∀ x, (a x).f = f)
    (hs : Separated (layer f.S f.b)) {w : Word d}
    {p : P.U.T → Option (Fin 3) → Line} (same : c.Same s t)
    (hw : Access.Reads (eval t w) I O (fun x => ((a x).assign (p x)).q))
    (j : F.ι) (i : Fin 3) (sep : Separated (target F Y j)) (m : (F.cells j).T → Line)
    (hp : ∀ x, p (index M F j x) (some i) = Access.program hs (m x)) :
    eval t (Access.repair w (c.input j i) (c.output j i) (c.transfer j i)) = paste sep m := by
  have es : shifts M F a j = fun _ => f.S :=
    funext fun x => congrArg Frame.S (common (index M F j x))
  have ti : Separated (terminal M F I a j i) :=
    fun _ _ _ _ e => index_injective M F j (hi e)
  have to' : Separated (terminal M F O a j i) :=
    fun _ _ _ _ e => index_injective M F j (ho e)
  have hc (x : (F.cells j).T) (z : ℝ) :
      eval s (c.transfer j i) (target F Y j x z) = terminal M F O a j i x (f.b z) := by
    have e := h.transfer j i x z
    rw [common] at e
    exact e
  rw [Access.eval_repair,same.input,same.output,same.transfer,
    (h.input j i).eq ti,(h.output j i).eq to',es]
  exact Access.fixed_extract (α := fun _ => κ) (β := fun _ => Option (Fin 3))
    (A := fun x => (a (index M F j x)).assign (p (index M F j x)))
    (index_sep M F hi j) (index_sep M F ho j) sep (fun _ => some i)
    (fun _ => f.S) (fun _ => f.b) (fun _ => hs) m
    (fun x => (good (index M F j x)).terminal_change _) (fun x => hw (index M F j x)) hp hc

theorem Ready.store (h : Ready M F c s I O a Y)
    (hi : Separated I) (ho : Separated O) (good : ∀ x, (a x).Good)
    {f : Frame κ (Option (Fin 3))} (common : ∀ x, (a x).f = f)
    {cut : ℤ → ℝ} {R : ℝ} {K : Line} {sense : Bool}
    (G : Transport.Guarded M.t cut R K) (repeated : M.Repeats G)
    (wide : ∀ i, 4*R < M.t (i+1) - M.t i) (pos : 0 < R)
    (hy : L.maps (M.template sense) Y) (w : Word d) :
    ∃ p : P.U.T → Option (Fin 3) → Line, Regular (C := P.U) p ∧ (∀ x, p x none = 1) ∧
      ∀ t : Tuple d, c.Same s t →
        Access.Reads (eval t w) I O (fun x => ((a x).assign (p x)).q) →
        eval t (read M F c w) = K := by
  obtain ⟨x,hx⟩ := P.U.nonempty
  have hs : Separated (layer f.S f.b) := by
    rw [← common ⟨x,hx⟩]
    exact h.spaced _
  choose m hm hr using M.terminal F G repeated wide pos hy
  obtain ⟨p,hp,hn,he⟩ := programs M F hs m hr
  refine ⟨p,hp,hn,?_⟩
  intro t same hw
  unfold read
  apply (M.assignment F).read_guarded G M.dir M.tag
  intro j i
  exact (h.extract hi ho good common hs same hw j i (M.sep_lift F j hy) (m j i) (he j i)).trans
    (hm j i)

#print axioms Ready.extract
#print axioms Ready.store
end K2180.Witness

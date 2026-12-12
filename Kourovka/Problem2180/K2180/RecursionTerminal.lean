import K2180.RecursionWords
import K2180.Transport

/-!
# The two nonrecursive uses of terminal slots

A terminal may contain an ordinary stack to be read once and then held
fixed, or a varying slot to be presented directly in the new coordinates.
The only hypotheses on the old access word are its prescribed restrictions.
-/
namespace K2180.Recursion.Access
open Set
noncomputable section

variable {ι : Type*} {I O Y X : ι → Chart} {U V W W' C : Line}
    {α β : ι → Type*} {A : ∀ i, Record (α i) (β i)}

def terminalChart (I : ι → Chart) (A : ∀ i, Record (α i) (β i)) (j : ∀ i, β i)
    (i : ι) : Chart := (I i).comp ((A i).f.t (j i))

theorem terminal_sep (h : Separated I) (A : ∀ i, Record (α i) (β i))
    (j : ∀ i, β i) : Separated (terminalChart I A j) :=
  fun _ _ _ _ eq => h eq

theorem terminal_lf (h : LocallyFinite fun i => range (I i))
    (A : ∀ i, Record (α i) (β i)) (j : ∀ i, β i) :
    LocallyFinite fun i => range (terminalChart I A j i) :=
  h.subset (fun i _ ⟨x,e⟩ => ⟨(A i).f.t (j i) x,e⟩)

theorem wanders {S : Line} {b : Chart} (h : Separated (layer S b)) :
    Transport.Wanders S (range b) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  rintro z ⟨_,⟨x,rfl⟩,rfl⟩ ⟨_,⟨y,rfl⟩,e⟩
  exact hnm (h (i := n) (j := m) (x := x) (y := y) e.symm)

theorem shift_lift {S S' : Line} {b b' : Chart} {L : Enlargement}
    (hs : L.maps S S') (hb : L.maps b b') (h : Separated (layer S b)) :
    Separated (layer S' b') := by
  have e (n : ℕ) (x : ℝ) : L.π (layer S' b' n x) = layer S b n (L.π x) := by
    induction n with
    | zero => rw [layer_zero,layer_zero,L.proj hb]
    | succ n ih => rw [← layer_step,← layer_step,L.proj hs,ih]
  intro n m x y eq
  have he := congrArg L.π eq
  rw [e,e] at he
  exact h he

def program {S : Line} {b : Chart} (h : Separated (layer S b)) (m : Line) : Line :=
  Transport.stack (wanders h) (h := b.put m) (fun _ hx => b.put_off _ hx)

theorem program_read {S : Line} {b : Chart} (h : Separated (layer S b)) (m : Line) :
    program h m * S * (program h m)⁻¹ * S⁻¹ = b.put m :=
  Transport.stack_comm (wanders h) (h := b.put m) (fun _ hx => b.put_off _ hx)

theorem fixed_extract (hi : Separated I) (ho : Separated O) (hy : Separated Y)
    (j : ∀ i, β i) (S : ι → Line) (b : ι → Chart)
    (hs : ∀ i, Separated (layer (S i) (b i))) (m : ι → Line)
    (h : ∀ i, (A i).Good)
    (hw : Reads W I O (fun i => (A i).q))
    (hp : ∀ i, (A i).p (j i) = program (hs i) (m i))
    (hc : ∀ i x, C (Y i x) = terminalChart O A j i (b i x)) :
    read W (paste (terminal_sep hi A j) S) (paste (terminal_sep ho A j) S) C =
      paste hy m := by
  have r : Reads W (terminalChart I A j) (terminalChart O A j)
      (fun i => program (hs i) (m i)) := by
    intro i x
    dsimp only
    rw [← hp i]
    exact terminal h hw j i x
  unfold read
  rw [r.conj _ (terminal_sep ho A j),paste_quot]
  have e := fun i => program_read (hs i) (m i)
  exact (congrArg (fun g : ι → Line => C⁻¹ * paste (terminal_sep ho A j) g * C)
    (funext e)).trans (transfer (terminal_sep ho A j) hy b hc m)

/-- A new assignment to other terminals leaves the old extraction exactly
unchanged. The fixed terminal can be any previously lifted baseline. -/
theorem fixed_held (hi : Separated I) (ho : Separated O) (j : ∀ i, β i)
    (h : ∀ i, (A i).Good) (p' : ∀ i, β i → Line)
    (hw : Reads W I O (fun i => (A i).q))
    (hw' : Reads W' I O (fun i => ((A i).assign (p' i)).q))
    (hp : ∀ i, p' i (j i) = (A i).p (j i))
    {S : ι → Line} (hu : Held (terminalChart I A j) S U) (V C : Line) :
    read W' U V C = read W U V C := by
  have r : Reads W (terminalChart I A j) (terminalChart O A j)
      (fun i => (A i).p (j i)) := terminal h hw j
  have r' : Reads W' (terminalChart I A j) (terminalChart O A j)
      (fun i => (A i).p (j i)) := by
    intro i x
    dsimp only
    rw [← hp i]
    exact terminal (A := fun i => (A i).assign (p' i))
      (fun i => (h i).terminal_change (p' i)) hw' j i x
  unfold read
  rw [hu.eq (terminal_sep hi A j),r.conj _ (terminal_sep ho A j),
      r'.conj _ (terminal_sep ho A j)]

/-- A fixed pair of transports exposes a free terminal at each site. -/
theorem expose (h : ∀ i, (A i).Good) (hw : Reads W I O (fun i => (A i).q))
    (j : ∀ i, β i) (hu : ∀ i x, U (X i x) = terminalChart I A j i x)
    (hv : ∀ i x, V (Y i x) = terminalChart O A j i x) :
    Reads (V⁻¹ * W * U) X Y (fun i => (A i).p (j i)) := by
  intro i x
  apply V.injective
  change V (V.symm (W (U (X i x)))) = _
  rw [OrderIso.apply_symm_apply,hu,hv]
  exact terminal h hw j i x

variable {d : ℕ}

def exposeWord (w u v : Word d) : Word d :=
  ((FreeGroup.mk v)⁻¹ * FreeGroup.mk w * FreeGroup.mk u).toWord

theorem eval_expose (s : History.Tuple d) (w u v : Word d) :
    eval s (exposeWord w u v) = (eval s v)⁻¹ * eval s w * eval s u := by
  simp only [eval,exposeWord,FreeGroup.mk_toWord,map_mul,map_inv]

#print axioms fixed_extract
#print axioms fixed_held
#print axioms expose
end
end K2180.Recursion.Access

import K2180.WitnessCode

/-! A family of shifts and transports chosen before the final enlargement.
Only the input shift support is needed after filling the fixed terminals. -/
noncomputable section
namespace K2180.Witness
open Set History Local Recursion

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r}
  (M : Transport.Markers P) (F : Windows.Partition P.V (4*M.working))
  {κ : Type} {d : ℕ}

def shifts (a : P.U.T → Record κ (Option (Fin 3))) (j : F.ι) (p : (F.cells j).T) :=
  (a (index M F j p)).f.S

def Held (c : Code F.ι d) (s : Tuple d) (I : P.U.T → Chart)
    (a : P.U.T → Record κ (Option (Fin 3))) : Prop :=
  ∀ j i, Access.Held (terminal M F I a j i) (shifts M F a j) (eval s (c.input j i))

structure Ready (c : Code F.ι d) (s : Tuple d) (I O : P.U.T → Chart)
    (a : P.U.T → Record κ (Option (Fin 3))) (Y : Chart) : Prop where
  input : Held M F c s I a
  output : ∀ j i, Access.Held (terminal M F O a j i) (shifts M F a j) (eval s (c.output j i))
  transfer : ∀ j i p x, eval s (c.transfer j i) (target F Y j p x) =
    terminal M F O a j i p ((a (index M F j p)).f.b x)
  spaced : ∀ x, Separated (layer (a x).f.S (a x).f.b)

theorem index_sep {I : P.U.T → Chart} (h : Separated I) (j : F.ι) :
    Separated (fun p => I (index M F j p)) :=
  fun _ _ _ _ he => index_injective M F j (h he)

theorem index_lf {I : P.U.T → Chart} (h : LocallyFinite fun i => range (I i)) (j : F.ι) :
    LocallyFinite fun p => range (I (index M F j p)) := by
  intro x
  obtain ⟨V,hV,hf⟩ := h x
  exact ⟨V,hV,hf.preimage (index_injective M F j).injOn⟩

variable {M F} {a : P.U.T → Record κ (Option (Fin 3))} {I O : P.U.T → Chart}
  {s : Tuple d} {c : Code F.ι d} {Y : Chart}

theorem held_bare
    (hs : ∀ x, (a x).f.S = shift inner)
    (ht : ∀ x i, (a x).f.t (some i) = spare (i.val + 1))
    (hi : Separated I) (hl : LocallyFinite fun i => range (I i))
    {j : F.ι} {i : Fin 3} {U : Line}
    (hu : U = paste (bare_sep M F hi j i) (fun _ => shift inner)) :
    Access.Held (terminal M F I a j i) (shifts M F a j) U := by
  have et : terminal M F I a j i = bare M F I j i := by
    funext p
    rw [terminal,ht]
    rfl
  have es : shifts M F a j = fun _ => shift inner := funext fun _ => hs _
  rw [et,es,hu]
  have lf : LocallyFinite fun p => range (bare M F I j i p) :=
    (index_lf M F hl j).subset (fun p _ ⟨x,e⟩ => ⟨spare (i.val+1) x,e⟩)
  apply Access.guarded _ lf
  intro p x hx
  apply inner.put_off
  rintro ⟨y,rfl⟩
  exact hx (inner_mem y)

theorem Ready.of_bare
    (hs : ∀ x, (a x).f.S = shift inner) (hb : ∀ x, (a x).f.b = inner.comp small)
    (ht : ∀ x i, (a x).f.t (some i) = spare (i.val + 1))
    (hi : Separated I) (ho : Separated O)
    (li : LocallyFinite fun i => range (I i)) (lo : LocallyFinite fun i => range (O i))
    (hu : ∀ j i, eval s (c.input j i) = paste (bare_sep M F hi j i) (fun _ => shift inner))
    (hv : ∀ j i, eval s (c.output j i) = paste (bare_sep M F ho j i) (fun _ => shift inner))
    (hc : ∀ j i p x, eval s (c.transfer j i) (target F Y j p x) =
      bare M F O j i p ((inner.comp small) x)) :
    Ready M F c s I O a Y where
  input j i := held_bare hs ht hi li (hu j i)
  output j i := held_bare hs ht ho lo (hv j i)
  transfer j i p x := by rw [terminal,ht,hb]; exact hc j i p x
  spaced x := by rw [hs,hb]; exact shift_separated inner

#print axioms Ready.of_bare
end K2180.Witness

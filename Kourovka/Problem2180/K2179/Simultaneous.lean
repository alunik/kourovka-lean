import K2179.Expand

/-! Simultaneous reduction for entire words, with a surviving exact
occurrence of the next parameter. -/
namespace K2179.Letters
open K2179.Sep K2179.Layers K2179.Bridge K2179.NormalForm K2179.Wandering
noncomputable section

/-- The restriction of parameter space used for the whole finite list. -/
def specialize (p : Word) (M : ℕ) (f : Insert.Pair) := into p (move M f)

theorem specialize_valid (p : Word) (M : ℕ) {f : Insert.Pair} (hf : Insert.Valid f) :
    Insert.Valid (specialize p M f) := into_valid p (move_valid M hf)

theorem specialize_in (p : Word) (M : ℕ) (f : Insert.Pair) (x : Bits) :
    specialize p M f false (front (p ++ Insert.addresses M) x) =
      front (p ++ Insert.addresses (M+1)) (f false x) := by
  rw [front_append, front_append, specialize, into_in, front_eq (Insert.addresses M), front_eq (Insert.addresses (M+1))]
  change front p (Insert.binaryShift false
    (Insert.pack (box M) (fun _ => f) false (Insert.put (box M ()) x))) = _
  rw [Insert.pack_in (separate M)]
  exact congrArg (front p) (Wandering.right M _)

theorem simultaneous {τ : Type} [Finite τ] (W : τ → List Letter) (u : Word) :
    ∃ (p : Word) (M : ℕ) (R : τ → Letter),
      1 ≤ M ∧ ∀ t, ∀ {f : Insert.Pair} (hf : Insert.Valid f),
        run (W t) (specialize_valid (u ++ p) M hf) = (R t).atPair hf := by
  choose T l he using fun t => expand (W t)
  let A := ⋃ t, {i | i ∈ l t}
  have hA : A.Finite := Set.finite_iUnion (fun t => List.finite_toSet (l t))
  let _ : Finite A := hA.to_subtype
  let a : A → Atom := Subtype.val
  let L := fun t => (l t).attach.map (fun i => (⟨i.val, Set.mem_iUnion.mpr ⟨t,i.property⟩⟩ : A))
  have hl (t : τ) : (L t).map a = l t := by
    unfold L a
    rw [List.map_map]
    exact List.attach_map_subtype_val (l t)
  obtain ⟨M,hm⟩ := (Set.finite_range (fun t => (L t).length)).bddAbove
  obtain ⟨p, hp, hT⟩ := ready a T u
  choose R hR using fun t => reassemble a _ hp (T t) (hT t) (L t) (M+1) (Nat.le_succ_of_le (hm ⟨t,rfl⟩))
  refine ⟨p,M+1,R,by omega,fun t f hf => ?_⟩
  exact (he t _ (move_valid (M+1) hf)).trans (by simpa only [hl] using hR t hf)

#print axioms simultaneous
end
end K2179.Letters

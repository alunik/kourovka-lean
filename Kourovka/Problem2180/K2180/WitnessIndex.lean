import K2180.WitnessCode

/-! A finite set of regular profiles on controller types induces a
single regular profile on the corresponding entrance sites. -/
noncomputable section
namespace K2180.Witness
open Set History Local Recursion
open K2179.Selectors (word_shrink)

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r}
  (M : Transport.Markers P) (F : Windows.Partition P.V (4*M.working))
  {β : Type}

theorem controller_index (j : F.ι) (p : (F.cells j).T) :
    Transport.controller P (index M F j p) = ⟨p,F.sub j p.property⟩ :=
  M.numbered F j p

theorem collect (m : ∀ j : F.ι, (F.cells j).T → β)
    (hm : ∀ j, Regular (C := F.cells j) (m j)) :
    ∃ p : P.U.T → β, Regular (C := P.U) p ∧
      ∀ j x, p (index M F j x) = m j x := by
  let v (p : P.V.T) := m (F.tag p) ⟨p,F.belongs p⟩
  have at_cell (j : F.ι) (p : P.V.T) (hp : p.val ∈ (F.cells j).T) :
      v p = m j ⟨p,hp⟩ := by
    have he := F.unique p j hp
    subst j
    rfl
  choose n h using hm
  have := F.finite
  obtain ⟨R,hR⟩ := (finite_range (fun j => (F.cells j).radius + n j)).bddAbove
  have same (p q : P.V.T) (e : label R p = label R q) : v p = v q := by
    let j := F.tag p
    have b : (F.cells j).radius + n j ≤ R := hR (mem_range_self j)
    have hp : p.val ∈ (F.cells j).T := F.belongs p
    have hq : q.val ∈ (F.cells j).T :=
      ((F.cells j).rule _ _ (word_shrink e (by omega : (F.cells j).radius ≤ R))).mp hp
    rw [at_cell j p hp,at_cell j q hq]
    exact h j _ _ (word_shrink e (by omega : n j ≤ R))
  refine ⟨fun x => v (Transport.controller P x),⟨2*P.k.natAbs + R,?_⟩,?_⟩
  · intro x y e
    exact same _ _ (shifted_label (k := P.k) e le_rfl)
  intro j p
  exact (congrArg v (controller_index M F j p)).trans (at_cell _ _ p.property)

theorem programs {S : Line} {b : Chart} (hs : Separated (layer S b))
    (m : ∀ j : F.ι, Fin 3 → (F.cells j).T → Line)
    (hm : ∀ j i, Regular (C := F.cells j) (m j i)) :
    ∃ p : P.U.T → Option (Fin 3) → Line, Regular (C := P.U) p ∧
      (∀ x, p x none = 1) ∧
      ∀ j i x, p (index M F j x) (some i) = Access.program hs (m j i x) := by
  let v (j : F.ι) (x : (F.cells j).T) (o : Option (Fin 3)) :=
    o.elim (1 : Line) (fun i => Access.program hs (m j i x))
  have regular (j : F.ι) : Regular (C := F.cells j) (v j) := by
    choose n hn using hm j
    obtain ⟨R,hR⟩ := (finite_range n).bddAbove
    refine ⟨R,?_⟩
    intro p q e
    funext o
    cases o with
    | none => rfl
    | some i =>
      have he := hn i p q (word_shrink e (hR (mem_range_self i)))
      exact congrArg (Access.program hs) he
  obtain ⟨p,hp,he⟩ := collect M F v regular
  refine ⟨p,hp,?_,fun j i x => congrFun (he j x) (some i)⟩
  intro x
  obtain ⟨n,rfl⟩ := M.u.surjective x
  obtain ⟨j,y,hy⟩ := (M.assignment F).cover n
  change M.number F j y = n at hy
  rw [← hy]
  exact congrFun (he j y) none

#print axioms programs
end K2180.Witness

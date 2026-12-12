import K965.Node
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases

namespace K965

private theorem decomposition {H : Subgroup P} (x : up H) :
    ∃ (s : Equiv.Perm I) (f : I → P), (∀ i, f i ∈ H) ∧ x.val = node s f :=
  x.property

private noncomputable def rootPerm {H : Subgroup P} (x : up H) : Equiv.Perm I :=
  (decomposition x).choose

private theorem rootPerm_eq {H : Subgroup P} (x : up H)
    {s : Equiv.Perm I} {f : I → P} (e : x.val = node s f) : rootPerm x = s := by
  obtain ⟨_, _, hx⟩ := (decomposition x).choose_spec
  exact (node_inj.mp (hx.symm.trans e)).1

/-- Project a one-level extension onto its action on the three letters. -/
private noncomputable def rootProjection (H : Subgroup P) : up H →* Equiv.Perm I where
  toFun := rootPerm
  map_one' := rootPerm_eq (1 : up H) node_one.symm
  map_mul' x y := by
    obtain ⟨f, _, hx⟩ := (decomposition x).choose_spec
    obtain ⟨h, _, hy⟩ := (decomposition y).choose_spec
    exact rootPerm_eq (x * y)
      ((congrArg₂ (· * ·) hx hy).trans (node_mul _ _ f h))

private def sectionTuple {H : Subgroup P} (p : H × H × H) (i : I) : H :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

/-- Place three independent elements below a fixed first level. -/
private def belowRoot (H : Subgroup P) : (H × H × H) →* up H where
  toFun p := ⟨node 1 (fun i => (sectionTuple p i).val),
    1, fun i => (sectionTuple p i).val, fun i => (sectionTuple p i).property, rfl⟩
  map_one' := by
    apply Subtype.ext
    refine Eq.trans ?_ node_one
    apply congrArg (node 1)
    funext i
    fin_cases i <;> rfl
  map_mul' p q := by
    apply Subtype.ext
    change node 1 (fun i => (sectionTuple (p * q) i).val) =
      node 1 (fun i => (sectionTuple p i).val) * node 1 (fun i => (sectionTuple q i).val)
    rw [node_mul, mul_one]
    apply congrArg (node 1)
    funext i
    fin_cases i <;> rfl

/-- The extension is soluble because its kernel is an image of three copies
of H and S₃ is soluble. -/
theorem solvable_up (H : Subgroup P) [Group.IsSolvable H] : Group.IsSolvable (up H) := by
  have : Group.IsSolvable (Equiv.Perm I) := Equiv.Perm.isSolvable (by
    change Nat.card (Fin 3) ≤ 4
    rw [Nat.card_fin]
    decide)
  apply Group.isSolvable_of_ker_le_range (belowRoot H) (rootProjection H)
  intro x hx
  obtain ⟨s, f, hf, e⟩ := decomposition x
  have hs : s = 1 := (rootPerm_eq x e).symm.trans hx
  subst s
  refine ⟨(⟨f 0, hf 0⟩, ⟨f 1, hf 1⟩, ⟨f 2, hf 2⟩), ?_⟩
  apply Subtype.ext
  refine Eq.trans ?_ e.symm
  apply congrArg (node 1)
  funext i
  fin_cases i <;> rfl

end K965

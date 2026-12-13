import K419.Local

namespace K419
open Group
universe u
variable {Q : Type u} [Group Q]

/-- Evaluation remembers the target subgroup of its own coordinate. -/
def entry (i : Rows Q × ℕ) : supportGroup Q →* i.1.val where
  toFun r := ⟨r.val i, r.property.1 i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A common finite support for an entire finitely generated subgroup. -/
theorem commonSupport (U : Subgroup (supportGroup Q)) (hu : U.FG) :
    ∃ s : Set (Rows Q × ℕ), s.Finite ∧ ∀ x : U, ∀ i ∉ s, x.val.val i = 1 := by
  obtain ⟨T, he, ht⟩ := (Subgroup.fg_iff U).mp hu
  let s := ⋃ t ∈ T, Function.mulSupport t.val
  have hs : s.Finite := ht.biUnion fun t _ => t.property.2
  refine ⟨s, hs, fun x i hi => ?_⟩
  have hle : U ≤ (entry i).ker := by
    rw [← he, Subgroup.closure_le]
    intro t h
    change entry i t = 1
    apply Subtype.ext
    change t.val i = 1
    by_contra hn
    exact hi (Set.mem_biUnion h hn)
  exact congrArg Subtype.val (show entry i x.val = 1 from hle x.property)

/-- Over any finite set of coordinates, the joint evaluation has finite
solvable target. We construct this target by binary products. -/
theorem bundle (hq : LF Q) (U : Subgroup (supportGroup Q)) (hu : U.FG)
    (s : Set (Rows Q × ℕ)) (hs : s.Finite) :
    ∃ (P : Type u) (_ : Group P), Finite P ∧ Group.IsSolvable P ∧
      ∃ f : U →* P, ∀ x y : U, f x = f y → ∀ i ∈ s, x.val.val i = y.val.val i := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨↥(⊥ : Subgroup Q), inferInstance, inferInstance, inferInstance, 1, ?_⟩
    intro _ _ _ _ hi
    cases hi
  | @insert i t _ _ ih =>
    obtain ⟨P, gp, fp, sp, f, hf⟩ := ih
    let e := entry i
    have hfg := fgImage U hu e
    have hfin := finiteSub hq i.1.val _ hfg
    have hsol := i.1.property _ hfg
    refine ⟨P × ↥(U.map e), inferInstance, inferInstance, inferInstance,
      f.prod (e.subgroupMap U), ?_⟩
    intro x y h j hj
    rcases Set.mem_insert_iff.mp hj with rfl | hmem
    · exact congrArg (fun z : P × ↥(U.map e) => z.2.val.val) h
    · exact hf x y (congrArg Prod.fst h) j hmem

theorem restrictedLocal (hq : LF Q) : LF (supportGroup Q) ∧ LS (supportGroup Q) := by
  suffices ∀ U : Subgroup (supportGroup Q), U.FG → Finite U ∧ Group.IsSolvable U from
    ⟨fun U hu => (this U hu).1, fun U hu => (this U hu).2⟩
  intro U hu
  obtain ⟨s, hs, hx⟩ := commonSupport U hu
  obtain ⟨P, gp, fp, sp, f, hf⟩ := bundle hq U hu s hs
  have hfi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact hf x y h i hi
    · exact (hx x i hi).trans (hx y i hi).symm
  exact ⟨Finite.of_injective f hfi, isSolvable_of_isSolvable_injective hfi⟩

end K419

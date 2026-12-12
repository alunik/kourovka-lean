import Mathlib.Data.Set.Finite.Range
import Kohl.EncodePerm
import Kohl.EncodeRelations

/-! Realisation of the rule graph as orbits of finitely many class transpositions. -/
namespace Kohl
namespace Encoding

abbrev Pair := {p : Row × Row // Allowed p.1 p.2}

noncomputable def generator (d : Pair) : Equiv.Perm ℤ :=
  (perm_of_pair d.property).choose

noncomputable def generators : Set (Equiv.Perm ℤ) := Set.range generator

theorem generator_spec (d : Pair) :
    IsCT (generator d) ∧
      (∀ i, generator d (pack false (d.val.1.atIndex i)) = pack true (d.val.2.atIndex i)) ∧
      ∀ x, Conn (project x) (project (generator d x)) :=
  (perm_of_pair d.property).choose_spec

private theorem along {a b : Row} (h : Allowed a b) (i : ℤ) :
    Related generators (pack false (a.atIndex i)) (pack true (b.atIndex i)) := by
  let d : Pair := ⟨(a,b), h⟩
  have hd : generator d ∈ generators := ⟨d,rfl⟩
  exact ⟨generator d, Subgroup.subset_closure hd, (generator_spec d).2.1 i⟩

private theorem copies (p : Node) :
    Related generators (pack false p) (pack true p) := by
  rcases p with ⟨t,x⟩
  have h : Allowed (whole t) (whole t) := Or.inl ⟨t,rfl,rfl⟩
  simpa only [whole_at] using along h x

private theorem to_first_copy (x : ℤ) : Related generators x (pack false (project x)) := by
  obtain ⟨c,hc⟩ := pack_project x
  cases c
  · rw [hc]
    exact stay _
  · have h := undo (copies (project x))
    rw [hc] at h
    exact h

private theorem lift_edge (p q : Node) (e : Edge p q) :
    Related generators (pack false p) (pack false q) := by
  obtain ⟨a,b,h,i,rfl,rfl⟩ := edge_rows e
  exact compose (along (a := a) (b := b) (Or.inr h) i) (undo (copies _))

theorem correspond (x y : ℤ) :
    Related generators x y ↔ Conn (project x) (project y) := by
  constructor
  · refine project_orbit project ?_ x y
    rintro g ⟨d,rfl⟩
    exact (generator_spec d).2.2
  · intro h
    exact compose (to_first_copy x)
      (compose (lift_path (pack false) lift_edge h) (undo (to_first_copy y)))

end Encoding
open Encoding

theorem encode : ∃ (s : Set (Equiv.Perm ℤ)) (π : ℤ → Node),
    s.Finite ∧ (∀ g ∈ s, IsCT g) ∧ Function.Surjective π ∧
    (∀ x : ℤ, (π x).2.natAbs ≤ x.natAbs + 1) ∧
    ∀ x y : ℤ, Related s x y ↔ Conn (π x) (π y) := by
  classical
  let _ : Fintype Row := Fintype.ofFinite Row
  let _ : Finite Pair := Finite.of_injective (fun p : Pair => p.val) Subtype.val_injective
  refine ⟨generators, project, Set.finite_range generator, ?_, ?_,
    project_bound, correspond⟩
  · rintro g ⟨d,rfl⟩
    exact (generator_spec d).1
  · exact fun p => ⟨pack false p, project_pack false p⟩

end Kohl

import Artamonov.Statement

set_option autoImplicit false

namespace Artamonov

/- Closing a set under group operations in finitely many stages. -/
private def stages {G : Type*} [Group G] (s : Set G) : ℕ → Set G
  | 0 => insert 1 s
  | n + 1 =>
    let a := stages s n
    a ∪ (Inv.inv '' a ∪ Set.image2 (· * ·) a a)

private theorem countable_of_generation {G : Type*} [Group G] (h : CountablyGenerated G) :
    Countable G := by
  obtain ⟨s, hs, hgen⟩ := h
  have hc : ∀ n, (stages s n).Countable := by
    intro n
    induction n with
    | zero => exact hs.insert 1
    | succ n ih => exact ih.union ((ih.image Inv.inv).union (ih.image2 ih (· * ·)))
  have hmono : Monotone (stages s) :=
    monotone_nat_of_le_succ fun _ _ hx => Or.inl hx
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hc).mono
  intro x hxuniv
  clear hxuniv
  have hx : x ∈ Subgroup.closure s := hgen.symm ▸ Subgroup.mem_top x
  apply Set.mem_iUnion.mpr
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact ⟨0, Set.mem_insert_of_mem _ hy⟩
  | one => exact ⟨0, Set.mem_insert _ _⟩
  | inv y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr (Or.inl ⟨y, hn, rfl⟩)⟩
  | mul y z _ _ ih ik =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := ik
    exact ⟨max m n + 1, Or.inr (Or.inr
      ⟨y, hmono (le_max_left m n) hm, z, hmono (le_max_right m n) hn, rfl⟩)⟩

theorem not_countablyGenerated {P : Type} [Group P] (hu : Uncountable P) :
    ¬ CountablyGenerated P :=
  fun h => not_countable_iff.mpr hu (countable_of_generation h)

/- Each element uses only finitely many of the generating subsets. -/
private theorem finite_support {P J : Type*} [Group P] (s : J → Set P)
    {x : P} (hx : x ∈ Subgroup.closure (⋃ j, s j)) :
    ∃ E : Set J, E.Finite ∧ x ∈ Subgroup.closure (⋃ j ∈ E, s j) := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact ⟨{j}, Set.finite_singleton j, Subgroup.subset_closure
      (Set.mem_iUnion₂.mpr ⟨j, Set.mem_singleton j, hj⟩)⟩
  | one => exact ⟨∅, Set.finite_empty, Subgroup.one_mem _⟩
  | inv y _ ih =>
    obtain ⟨E, hE, hy⟩ := ih
    exact ⟨E, hE, Subgroup.inv_mem _ hy⟩
  | mul y z _ _ ih ik =>
    obtain ⟨E, hE, hy⟩ := ih
    obtain ⟨F, hF, hz⟩ := ik
    refine ⟨E ∪ F, hE.union hF, Subgroup.mul_mem _ ?_ ?_⟩
    · refine Subgroup.closure_mono ?_ hy
      intro a ha
      obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp ha
      exact Set.mem_iUnion₂.mpr ⟨j, Or.inl hj, h⟩
    · refine Subgroup.closure_mono ?_ hz
      intro a ha
      obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp ha
      exact Set.mem_iUnion₂.mpr ⟨j, Or.inr hj, h⟩

private theorem subgroup_M {P : Type} [Group P] (hM : M P) (Q : Subgroup P) : M Q := by
  constructor
  · intro x
    exact Subtype.ext (hM.1 x)
  · intro x y z t
    exact Subtype.ext (hM.2 x y z t)

theorem not_coproduct.{w,z} {P : Type} [Group P] (hM : M P) (hu : Uncountable P)
    (t : P) (hkill : ∀ f : P →* P, f t = 1 → ∀ x, f x = 1) :
    ¬ CoproductOfCountable.{w,z} P := by
  classical
  rintro ⟨J, H, inst, hH, i, hup⟩
  let : ∀ j, Group (H j) := inst
  let s : J → Set P := fun j => Set.range (i j)
  let Q := Subgroup.closure (⋃ j, s j)
  -- The universal property gives a section of the inclusion of Q.
  have hall : ∀ x : P, x ∈ Q := by
    let u : ∀ j, H j →* Q := fun j => (i j).codRestrict Q fun x =>
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨j, ⟨x, rfl⟩⟩)
    obtain ⟨g, hg, _⟩ := hup Q (subgroup_M hM Q) u
    obtain ⟨_, _, huniq⟩ := hup P hM i
    have hcomp : Q.subtype.comp g = MonoidHom.id P := by
      apply Eq.trans _ (huniq (MonoidHom.id P) (fun _ => rfl)).symm
      apply huniq
      intro j
      rw [MonoidHom.comp_assoc, hg]
      rfl
    intro x
    have he : (g x : P) = x := DFunLike.congr_fun hcomp x
    exact he ▸ (g x).property
  obtain ⟨E, hE, ht⟩ := finite_support s (hall t)
  -- Erase the factors that occur in t and keep every other structural map.
  let a : ∀ j, H j →* P := fun j => if j ∈ E then 1 else i j
  obtain ⟨f, hf, _⟩ := hup P hM a
  have hft : f t = 1 := by
    apply MonoidHom.mem_ker.mp
    refine (Subgroup.closure_le f.ker).mpr ?_ ht
    intro x hx
    obtain ⟨j, hj, y, rfl⟩ := Set.mem_iUnion₂.mp hx
    have he : f (i j y) = a j y := DFunLike.congr_fun (hf j) y
    simp only [a, ite_eq_left hj] at he
    exact MonoidHom.mem_ker.mpr he
  have htriv := hkill f hft
  apply not_countablyGenerated hu
  refine ⟨⋃ j ∈ E, s j, hE.countable.biUnion ?_, eq_top_iff.mpr ?_⟩
  · intro j _
    let := countable_of_generation (hH j).2
    exact Set.countable_range (i j)
  · intro x _
    refine (Subgroup.closure_le _).mpr ?_ (hall x)
    intro y hy
    obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.mp hy
    by_cases hj : j ∈ E
    · exact Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨j, hj, ⟨v, rfl⟩⟩)
    · have he : f (i j v) = a j v := DFunLike.congr_fun (hf j) v
      simp only [a, ite_eq_right hj] at he
      rw [← he, htriv]
      exact Subgroup.one_mem _

end Artamonov

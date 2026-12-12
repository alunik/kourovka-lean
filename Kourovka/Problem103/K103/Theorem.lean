import K103.Substitution

/-! Finite derivations, followed by the two directions of the criterion. -/
set_option autoImplicit false
noncomputable section
universe u
namespace K103

variable {Y Z : Type u} {B : Basis Y} {D E : Basis Z}

theorem joint_mono (A : Basis Y) (h : E ⊆ D) :
    Subgroup.normalClosure (instances (joint A E)) ≤
      Subgroup.normalClosure (instances (joint A D)) := by
  apply Subgroup.normalClosure_mono
  rintro _ ⟨b, hb, v, rfl⟩
  refine ⟨b, ?_, v, rfl⟩
  exact Set.union_subset_union (Set.Subset.refl _) (Set.image_mono h) hb

/-- The directed union over finite subsystems is already a normal subgroup. -/
def finitePart (A : Basis Y) (F : Basis Z) : Subgroup (Word (Y ⊕ Z)) where
  carrier := {w | ∃ S : Basis Z, S ⊆ F ∧ S.Finite ∧ Derives (joint A S) w}
  one_mem' := ⟨∅, Set.empty_subset _, Set.finite_empty, Subgroup.one_mem _⟩
  mul_mem' := by
    rintro x y ⟨S, hS, fs, hx⟩ ⟨T, hT, ft, hy⟩
    exact ⟨S ∪ T, Set.union_subset hS hT, fs.union ft,
      Subgroup.mul_mem _ (joint_mono A (Set.subset_union_left (t := T)) hx)
        (joint_mono A (Set.subset_union_right (s := S)) hy)⟩
  inv_mem' := by
    rintro x ⟨S, hS, fs, hx⟩
    exact ⟨S, hS, fs, Subgroup.inv_mem _ hx⟩

instance finitePart_normal (A : Basis Y) (F : Basis Z) : (finitePart A F).Normal where
  conj_mem := by
    rintro x ⟨S, hS, fs, hx⟩ g
    exact ⟨S, hS, fs, Subgroup.Normal.conj_mem x hx g⟩

theorem finite_support {w : Word (Y ⊕ Z)} (h : Derives (joint B D) w) :
    ∃ S : Basis Z, S ⊆ D ∧ S.Finite ∧ Derives (joint B S) w := by
  have le : Subgroup.normalClosure (instances (joint B D)) ≤ finitePart B D := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨b, hb, v, rfl⟩
    rcases hb with hb | ⟨d, hd, rfl⟩
    · exact ⟨∅, Set.empty_subset _, Set.finite_empty,
        Subgroup.subset_normalClosure ⟨b, Or.inl hb, v, rfl⟩⟩
    · exact ⟨{d}, Set.singleton_subset_iff.mpr hd, Set.finite_singleton _,
        Subgroup.subset_normalClosure ⟨_, Or.inr ⟨d, Set.mem_singleton _, rfl⟩, v, rfl⟩⟩
  exact le h

theorem extend_of_minimal (m : Minimal B) (h : Consistent (joint B D)) :
    WordSolution B D := by
  have i : Included (joint B D) B := fun _ _ h' => (models_joint.mp h').1
  have j := m.2 _ _ (consistent_iff.mp h) i
  exact inclusion_iff.mp fun H _ hB => (models_joint.mp (j H hB)).2

theorem compatible (hB : HasNontrivial B) (s : WordSolution B D) :
    Consistent (joint B D) := by
  obtain ⟨G, g, hn, h⟩ := hB
  exact consistent_iff.mpr ⟨G, g, hn, models_joint.mpr ⟨h, inclusion_iff.mpr s G h⟩⟩

theorem necessary (m : Minimal B) : Criterion B := by
  refine ⟨consistent_iff.mpr m.1, ?_, ?_⟩
  · intro T F _ h
    by_contra h'
    exact h (extend_of_minimal m h')
  · intro T F hs
    apply extend_of_minimal m
    intro h
    obtain ⟨S, hS, fs, h'⟩ := finite_support h
    exact compatible m.1 (hs S hS fs) h'

theorem sufficient (h : Criterion B) : Minimal B := by
  refine ⟨consistent_iff.mp h.1, ?_⟩
  rintro T F ⟨G, g, hn, hG⟩ i
  apply inclusion_iff.mpr
  apply h.2.2 T F
  intro S hS fs
  have hm : Models S G := by
    obtain ⟨c, hc⟩ := hG
    exact ⟨c, fun v b hb => hc v b (hS hb)⟩
  have c : Consistent (joint B S) := consistent_iff.mpr
    ⟨G, g, hn, models_joint.mpr ⟨i G hG, hm⟩⟩
  by_contra hs
  exact c (h.2.1 T S fs hs)

/-- A characterization by bases, with no finiteness assumption on the alphabet or the laws. -/
theorem kourovka_10_3 : Answer.{u} := fun _ _ => ⟨necessary, sufficient⟩

end K103

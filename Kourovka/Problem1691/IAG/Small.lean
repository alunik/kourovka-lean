import IAG.Basic

set_option autoImplicit false
noncomputable section
namespace IAG
open Cardinal
universe u
variable {X : Type u} [Infinite X]

theorem Small.union {A B : Set X} (ha : Small A) (hb : Small B) : Small (A ∪ B) :=
  (mk_union_le A B).trans_lt (add_lt_of_lt (aleph0_le_mk X) ha hb)

theorem small_fin {A : Set X} (ha : A.Finite) : Small A := by
  exact (lt_aleph0_iff_set_finite.2 ha).trans_le (aleph0_le_mk X)

omit [Infinite X] in
theorem Small.extend {A : Set X} (ha : Small A) {f : X → X} (hf : Set.InjOn f A) :
    ∃ r : Equiv.Perm X, Set.EqOn r f A := by
  let e : A ↪ X := ⟨fun x => f x, fun x y h => Subtype.ext (hf x.2 y.2 h)⟩
  obtain ⟨r, hr⟩ := extend_function_of_lt e ha ⟨Equiv.refl X⟩
  exact ⟨r, fun x hx => hr ⟨x, hx⟩⟩

theorem fresh (P L E : Set X) (hp : P.Finite) (hl : L.Finite) (hd : Disjoint P L)
    (he : Small E) :
    ∃ r : Equiv.Perm X, (∀ x ∈ P, r x = x) ∧ Disjoint (r '' L) E := by
  classical
  obtain ⟨g⟩ := Cardinal.eq.mp (mk_compl_of_infinite (P ∪ E) ((small_fin hp).union he)).symm
  let f : X → X := fun x => if x ∈ P then x else (g x).val
  have hnot (x : X) : (g x).val ∉ P ∪ E := (g x).property
  have hinj : Set.InjOn f (P ∪ L) := by
    intro x _ y _ h
    unfold f at h
    split_ifs at h with hx hy hy
    · exact h
    · exact False.elim (hnot y (Or.inl (h ▸ hx)))
    · exact False.elim (hnot x (Or.inl (h.symm ▸ hy)))
    · exact g.injective (Subtype.ext h)
  obtain ⟨r, hr⟩ := (small_fin (hp.union hl)).extend hinj
  refine ⟨r, fun x hx => (hr (Or.inl hx)).trans (ite_eq_left hx), ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hy
  have hh : x ∉ P := fun h => Set.disjoint_left.mp hd h hx
  have heq : r x = (g x).val := (hr (Or.inr hx)).trans (ite_eq_right hh)
  exact hnot x (Or.inr (heq ▸ hy))

end IAG

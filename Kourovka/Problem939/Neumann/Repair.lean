import Mathlib.Data.Set.Card

/-! Matching two sets by a permutation with small support. -/

open Set

namespace Neumann

/-- Match the two pieces inside a support and fix every point outside it. -/
private theorem patch {Ω : Type} (A B S : Set Ω)
    (h : (A \ B) ∪ (B \ A) ⊆ S)
    (left : Nonempty (↥(S ∩ A) ≃ ↥(S ∩ B)))
    (right : Nonempty (↥(S \ (S ∩ A)) ≃ ↥(S \ (S ∩ B)))) :
    ∃ p : Equiv.Perm Ω, p '' A = B ∧ {x | p x ≠ x} ⊆ S := by
  classical
  obtain ⟨e⟩ := left
  obtain ⟨f⟩ := right
  let a := Equiv.Set.sumDiffSubset (show S ∩ A ⊆ S from inter_subset_left)
  let b := Equiv.Set.sumDiffSubset (show S ∩ B ⊆ S from inter_subset_left)
  let q : Equiv.Perm S := a.symm.trans ((e.sumCongr f).trans b)
  let p : Equiv.Perm Ω := q.extendDomain (p := fun x => x ∈ S) (Equiv.refl S)
  have fixed (x : Ω) (hx : x ∉ S) : p x = x :=
    Equiv.Perm.extendDomain_apply_not_subtype q (Equiv.refl S) hx
  have moves (x : ↥(S ∩ A)) : p x = (e x : Ω) := by
    have hq : q (a (Sum.inl x)) = b (Sum.inl (e x)) := by simp [q]
    calc
      p x = (q (a (Sum.inl x)) : Ω) :=
        Equiv.Perm.extendDomain_apply_image q (Equiv.refl S) (a (Sum.inl x))
      _ = (e x : Ω) := congrArg Subtype.val hq
  refine ⟨p, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hs : x ∈ S
    · rw [show p x = (e ⟨x, hs, hx⟩ : Ω) from moves ⟨x, hs, hx⟩]
      exact (e ⟨x, hs, hx⟩).property.2
    · rw [fixed x hs]
      exact Classical.byContradiction fun hn => hs (h (Or.inl ⟨hx, hn⟩))
  · intro y hy
    by_cases hs : y ∈ S
    · obtain ⟨x, he⟩ := e.surjective ⟨y, hs, hy⟩
      exact ⟨x, x.property.2, (moves x).trans (congrArg Subtype.val he)⟩
    · exact ⟨y, Classical.byContradiction (fun hn => hs (h (Or.inr ⟨hy, hn⟩))), fixed y hs⟩
  · intro x hx
    by_contra hn
    exact hx (fixed x hn)

private theorem equivInfinite {Ω : Type} [Countable Ω] {A B : Set Ω}
    (ha : A.Infinite) (hb : B.Infinite) : Nonempty (A ≃ B) := by
  have := ha.to_subtype
  have := hb.to_subtype
  exact Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 A).trans (Cardinal.mk_eq_aleph0 B).symm)

/-- Enlarge the discrepancy by small infinite subsets on either side of both partitions. -/
theorem repair {Ω : Type} [Countable Ω] (J : Set Ω → Prop)
    (subJ : ∀ ⦃A B⦄, A ⊆ B → J B → J A)
    (unionJ : ∀ ⦃A B⦄, J A → J B → J (A ∪ B))
    (tall : ∀ A : Set Ω, A.Infinite → ∃ S ⊆ A, S.Infinite ∧ J S)
    (A B : Set Ω) (ha : A.Infinite) (hb : B.Infinite)
    (hac : (Aᶜ).Infinite) (hbc : (Bᶜ).Infinite)
    (h : J ((A \ B) ∪ (B \ A))) :
    ∃ p : Equiv.Perm Ω, p '' A = B ∧ J {x | p x ≠ x} := by
  obtain ⟨U, hu, iu, ju⟩ := tall A ha
  obtain ⟨V, hv, iv, jv⟩ := tall B hb
  obtain ⟨W, hw, iw, jw⟩ := tall Aᶜ hac
  obtain ⟨Z, hz, iz, jz⟩ := tall Bᶜ hbc
  let S := ((A \ B) ∪ (B \ A)) ∪ ((U ∪ V) ∪ (W ∪ Z))
  have js : J S := unionJ h (unionJ (unionJ ju jv) (unionJ jw jz))
  have la : (S ∩ A).Infinite := iu.mono fun _ hx => ⟨Or.inr (Or.inl (Or.inl hx)), hu hx⟩
  have lb : (S ∩ B).Infinite := iv.mono fun _ hx => ⟨Or.inr (Or.inl (Or.inr hx)), hv hx⟩
  have ra : (S \ (S ∩ A)).Infinite :=
    iw.mono fun _ hx => ⟨Or.inr (Or.inr (Or.inl hx)), fun h' => hw hx h'.2⟩
  have rb : (S \ (S ∩ B)).Infinite :=
    iz.mono fun _ hx => ⟨Or.inr (Or.inr (Or.inr hx)), fun h' => hz hx h'.2⟩
  obtain ⟨p, hp, hs⟩ :=
    patch A B S subset_union_left (equivInfinite la lb) (equivInfinite ra rb)
  exact ⟨p, hp, subJ hs js⟩

private theorem equivFinite {Ω : Type} {A B : Set Ω}
    (ha : A.Finite) (hb : B.Finite) (h : A.ncard = B.ncard) : Nonempty (A ≃ B) :=
  Cardinal.eq.mp (by rw [← cast_ncard ha, ← cast_ncard hb, h])

/-- For finite sets of equal size it suffices to permute their union. -/
theorem repair_finite {Ω : Type} (A B : Set Ω) (ha : A.Finite) (hb : B.Finite)
    (h : A.ncard = B.ncard) :
    ∃ p : Equiv.Perm Ω, p '' A = B ∧ {x | p x ≠ x}.Finite := by
  let S := A ∪ B
  have hs : S.Finite := ha.union hb
  have hA : S ∩ A = A := inter_eq_self_of_subset_right subset_union_left
  have hB : S ∩ B = B := inter_eq_self_of_subset_right subset_union_right
  have hl : (S ∩ A).ncard = (S ∩ B).ncard := by rw [hA, hB, h]
  have hr : (S \ (S ∩ A)).ncard = (S \ (S ∩ B)).ncard := by
    rw [ncard_sdiff inter_subset_left (hs.inter_of_left A),
      ncard_sdiff inter_subset_left (hs.inter_of_left B), hl]
  have hd : (A \ B) ∪ (B \ A) ⊆ S := union_subset_union sdiff_subset sdiff_subset
  obtain ⟨p, hp, hsub⟩ := patch A B S hd
    (equivFinite (hs.inter_of_left A) (hs.inter_of_left B) hl)
    (equivFinite hs.sdiff hs.sdiff hr)
  exact ⟨p, hp, hs.subset hsub⟩

end Neumann

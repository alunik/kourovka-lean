import Protasov.Basic

/-! Finite satisfiability with a budget for forbidden point-color pairs. -/

namespace Protasov

open Finset

/- Repeated prohibitions can be discarded. Charge one unit per pair and
one more for each color that occurs. -/
private abbrev Bans := Finset (G × Color)

private def cost (P : Bans) : ℕ := P.card + (P.image Prod.snd).card

private theorem missing_color (P : Bans) (hP : cost P ≤ 7) :
    ∃ i : Color, i ∉ P.image Prod.snd := by
  by_contra! h
  have hall : P.image Prod.snd = univ := eq_univ_of_forall h
  have hcard : (P.image Prod.snd).card = 4 := by simp [hall, Color]
  have hle : (P.image Prod.snd).card ≤ P.card := card_image_le
  unfold cost at hP
  omega

private def forbid (P : Bans) (i : Color) {m : ℕ} (f : Fin m → G) : Bans :=
  P ∪ univ.image (fun j => (f j, i))

private theorem cost_forbid (P : Bans) (i : Color) {m : ℕ} (f : Fin m → G) :
    cost (forbid P i f) ≤ cost P + m + 1 := by
  have hpairs : (forbid P i f).card ≤ P.card + m := by
    unfold forbid
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact card_image_le.trans (by simp)
  have hsub : (forbid P i f).image Prod.snd ⊆ insert i (P.image Prod.snd) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    rcases mem_union.mp hp with hp | hp
    · exact mem_insert_of_mem (mem_image_of_mem _ hp)
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hp
      exact mem_insert_self _ _
  have hcolors := (card_le_card hsub).trans (card_insert_le _ _)
  unfold cost
  omega

/- Allocate the extra prohibitions to one side. In the second case there
is room for at most one old pair on the leaf side. -/
private theorem allocate (U V : Bans) (hu : cost U + V.card ≤ 7) (hv : cost V ≤ 7)
    (i : Color) (z : G) (f : Fin 4 → G) :
    ∃ A B : Bans, U ⊆ A ∧ V ⊆ B ∧ cost A ≤ 7 ∧ cost B ≤ 7 ∧
      ((z, i) ∈ A ∨ ∀ j, (f j, i) ∈ B) := by
  by_cases h : cost U ≤ 5
  · refine ⟨forbid U i (fun _ : Fin 1 => z), V, subset_union_left, Subset.rfl,
      (cost_forbid _ _ _).trans (by omega), hv, Or.inl ?_⟩
    exact mem_union_right _ (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
  · have hsmall : cost V ≤ 2 := by
      have hle : (V.image Prod.snd).card ≤ V.card := card_image_le
      unfold cost
      omega
    refine ⟨U, forbid V i f, Subset.rfl, subset_union_left, by omega,
      (cost_forbid _ _ _).trans (by omega), Or.inr ?_⟩
    intro j
    exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)

private theorem finite_sat_with_bans (t : Request → ℕ) (ht : Separable t) (S : Finset Star) :
    ∀ P : Bans, cost P ≤ 7 → ∃ c : G → Color,
      (∀ s ∈ S, Holds t s c) ∧ ∀ p ∈ P, c p.1 ≠ p.2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro P hP
    by_cases hS : S.Nonempty
    · obtain ⟨s, hs, b, hz, hf, hcut⟩ := ht S hS
      let U := P.filter (fun p => b p.1 = true)
      let V := P.filter (fun p => ¬ b p.1 = true)
      have hu : cost U + V.card ≤ 7 := by
        have hsum : U.card + V.card = P.card :=
          card_filter_add_card_filter_not (s := P) (fun p => b p.1 = true)
        have hsub : U ⊆ P := filter_subset _ _
        have hle : (U.image Prod.snd).card ≤ (P.image Prod.snd).card :=
          card_le_card (image_mono Prod.snd hsub)
        unfold cost at hP ⊢
        omega
      have hv : cost V ≤ 7 := by
        have hsub : V ⊆ P := filter_subset _ _
        exact (Nat.add_le_add (card_le_card hsub)
          (card_le_card (image_mono Prod.snd hsub))).trans hP
      obtain ⟨A, B, hUA, hVB, hA, hB, hnew⟩ :=
        allocate U V hu hv s.2.1 (center t s) (leaf s)
      -- Solve the same smaller family twice. Each surviving star will use
      -- just one of these two colorings because it lies on one side.
      have solve := ih (S.erase s) (erase_ssubset hs)
      obtain ⟨u, huS, huA⟩ := solve A hA
      obtain ⟨v, hvS, hvB⟩ := solve B hB
      refine ⟨fun x => if b x then u x else v x, ?_, ?_⟩
      · intro a ha
        by_cases he : a = s
        · subst a
          intro heq j
          simp only [hz, hf, ite_true, Bool.false_eq_true, ite_false] at heq ⊢
          rcases hnew with hnew | hnew
          · exact (huA _ hnew heq).elim
          · exact hvB _ (hnew j)
        · have hm := mem_erase.mpr ⟨he, ha⟩
          intro heq j
          cases h : b (center t a) with
          | true =>
            simp only [hcut a ha he j, h, ite_true] at heq ⊢
            exact huS a hm heq j
          | false =>
            simp only [hcut a ha he j, h, Bool.false_eq_true, ite_false] at heq ⊢
            exact hvS a hm heq j
      · intro p hp
        by_cases h : b p.1 = true
        · simp only [ite_eq_left h]
          exact huA p (hUA (mem_filter.mpr ⟨hp, h⟩))
        · simp only [ite_eq_right h]
          exact hvB p (hVB (mem_filter.mpr ⟨hp, h⟩))
    · obtain ⟨i, hi⟩ := missing_color P hP
      refine ⟨fun _ => i, fun a ha => (hS ⟨a, ha⟩).elim, ?_⟩
      intro p hp he
      exact hi (mem_image.mpr ⟨p, hp, he.symm⟩)

theorem finite_sat (t : Request → ℕ) (ht : Separable t) (S : Finset Star) :
    ∃ c : G → Color, ∀ s ∈ S, Holds t s c := by
  obtain ⟨c, hc, _⟩ := finite_sat_with_bans t ht S ∅ (by simp [cost])
  exact ⟨c, hc⟩

end Protasov

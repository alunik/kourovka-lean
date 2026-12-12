import K1845.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace K1845
open Finset

/-- At most p subgroups of index p cannot cover a finite group.
Removing the identity from every subgroup makes the counting bound strict. -/
theorem avoid {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (S : Finset (Subgroup G)) (hS : S.card ≤ p)
    (hcard : ∀ U ∈ S, Nat.card G = Nat.card U * p) :
    ∃ g : G, ∀ U ∈ S, g ∉ U := by
  classical
  let := Fintype.ofFinite G
  by_contra! h
  obtain ⟨A, hA, _⟩ := h 1
  let F : Subgroup G → Finset G := fun U => (univ.filter (fun g => g ∈ U)).erase 1
  have hF (U : Subgroup G) (hU : U ∈ S) : (F U).card = Nat.card A - 1 := by
    have hEq := Nat.eq_of_mul_eq_mul_right hp.out.pos
      ((hcard U hU).symm.trans (hcard A hA))
    have hcardU : (univ.filter (fun g => g ∈ U)).card = Nat.card U := by
      rw [← Fintype.card_subtype]
      exact (Nat.card_eq_fintype_card (α := {g : G // g ∈ U})).symm
    unfold F
    rw [card_erase_of_mem (by simp), hcardU, hEq]
  have hcov : (univ : Finset G).erase 1 ⊆ S.biUnion F := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := h x
    exact mem_biUnion.mpr ⟨U, hU, mem_erase.mpr
      ⟨(mem_erase.mp hx).1, mem_filter.mpr ⟨mem_univ _, hxU⟩⟩⟩
  have hle := (card_le_card hcov).trans card_biUnion_le
  rw [sum_const_nat hF, card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card, hcard A hA] at hle
  have hle' := hle.trans (Nat.mul_le_mul_right _ hS)
  rw [Nat.mul_comm p, Nat.sub_mul, one_mul] at hle'
  have hpos : p ≤ Nat.card A * p := Nat.le_mul_of_pos_left _ Nat.card_pos
  have := hp.out.two_le
  omega

/-- On an interval where each adjacent pair hits c, the other values
are covered by one representative from each disjoint pair. -/
private theorem pair_bound {α : Type*} [DecidableEq α] (u : ℕ → α) (c : α)
    (a b : ℕ) (hadj : ∀ i, a ≤ i → i+1 < b → u i = c ∨ u (i+1) = c) :
    (((Ico a b).image u).erase c).card ≤ (b-a+1)/2 := by
  let v : ℕ → α := fun k => if u (a+2*k) = c then u (a+2*k+1) else u (a+2*k)
  have hsub : ((Ico a b).image u).erase c ⊆ (range ((b-a+1)/2)).image v := by
    intro x hx
    obtain ⟨hne, hmem⟩ := mem_erase.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
    obtain ⟨hia, hib⟩ := mem_Ico.mp hi
    let k := (i-a)/2
    refine mem_image.mpr ⟨k, mem_range.mpr (by unfold k; omega), ?_⟩
    rcases (show a + 2*k = i ∨ a + 2*k + 1 = i by unfold k; omega) with h0 | h1
    · simp [v, h0, hne]
    · have he := (hadj (a+2*k) (by omega) (by omega)).resolve_right (h1 ▸ hne)
      simp [v, he, h1]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)

/-- The two intervals share their initial value. After this first entry
the remaining lengths have opposite parity. -/
theorem two_lists {α : Type*} [DecidableEq α] (u : ℕ → α) (q p : ℕ)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (hq2 : u q = u 2)
    (hadj : ∀ i, 2 ≤ i → i < q+p-1 → u i = u 2 ∨ u (i+1) = u 2) :
    ((Icc 2 p ∪ Ico q (q+p)).image u).card ≤ p := by
  let S := ((Ico 3 (p+1)).image u).erase (u 2)
  let T := ((Ico (q+1) (q+p)).image u).erase (u 2)
  have hS : S.card ≤ (p+1-3+1)/2 :=
    pair_bound u (u 2) 3 (p+1) (fun i hi hj => hadj i (by omega) (by omega))
  have hT : T.card ≤ (q+p-(q+1)+1)/2 :=
    pair_bound u (u 2) (q+1) (q+p) (fun i hi hj => hadj i (by omega) (by omega))
  have hsub : (Icc 2 p ∪ Ico q (q+p)).image u ⊆ insert (u 2) (S ∪ T) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    by_cases h : u i = u 2
    · exact mem_insert.mpr (.inl h)
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    rcases mem_union.mp hi with h1 | h2
    · obtain ⟨h1a, h1b⟩ := mem_Icc.mp h1
      have : i ≠ 2 := fun e => h (congrArg u e)
      exact .inl (mem_erase.mpr ⟨h, mem_image.mpr ⟨i, mem_Ico.mpr (by omega), rfl⟩⟩)
    · obtain ⟨h2a, h2b⟩ := mem_Ico.mp h2
      have : i ≠ q := fun e => h ((congrArg u e).trans hq2)
      exact .inr (mem_erase.mpr ⟨h, mem_image.mpr ⟨i, mem_Ico.mpr (by omega), rfl⟩⟩)
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  have := card_union_le S T
  omega

end K1845

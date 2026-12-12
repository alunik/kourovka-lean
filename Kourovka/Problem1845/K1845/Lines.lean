import K1845.Propagation
import K1845.Calc
import K1845.Base
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace K1845
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p n : ℕ} [hp : Fact p.Prime]

theorem MaxClass.line (h : MaxClass G p n) {i : ℕ} (hi : 2 ≤ i) (hn : i+1 < n) :
    ∃ Y : Subgroup G, Line p i Y := by
  have hi' : 1 ≤ i := by omega
  obtain ⟨v⟩ := h.coord hi (by omega)
  obtain ⟨d⟩ := h.coord (i := i+1) (by omega) hn
  obtain ⟨z,hz,ez⟩ := v.surj 1
  have h0 : ⁅(⊤ : Subgroup G), L G i⁆ ≤ L G (i+1) := (L_step_left hi').ge
  have h1 : ⁅(⊤ : Subgroup G), L G (i+1)⁆ ≤ L G (i+2) := (L_step_left (by omega : 1 ≤ i+1)).ge
  let f : G →* Multiplicative (ZMod p) :=
    { toFun := fun g => Multiplicative.ofAdd (d.val ⁅g,z⁆)
      map_one' := by simp
      map_mul' := fun x y => congrArg Multiplicative.ofAdd
        (d.comm_left_mul (by omega) h0 (mem_top x) (mem_top y) hz) }
  have hf (g : G) : g ∈ f.ker ↔ d.val ⁅g,z⁆ = 0 := Iff.rfl
  have hit (g y : G) (hy : y ∈ L G i) :
      ⁅g,y⁆ ∈ L G (i+2) ↔ v.val y * d.val ⁅g,z⁆ = 0 := by
    rw [← d.ker (next_mem hi' g hy), d.propRight v (by omega) h0 h1 (mem_top g) hy hz ez]
  have small : ⁅L G i,f.ker⁆ ≤ L G (i+2) := by
    rw [commutator_comm, commutator_le]
    intro g hg y hy
    exact (hit g y hy).mpr (by rw [(hf g).mp hg, mul_zero])
  have proper : f.ker ≠ ⊤ := by
    intro eq
    rw [eq, ← L_step hi'] at small
    exact (h.strictStep (by omega) hn).not_ge small
  refine ⟨f.ker, ?_, inferInstance, small, ?_⟩
  · have hr : Nat.card f.range = p := by
      have hd := f.range.card_subgroup_dvd_card
      rw [show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p] at hd
      rcases (Nat.dvd_prime hp.out).mp hd with he|he
      · have hk := Subgroup.card_ker_mul_card_range f
        rw [he, mul_one] at hk
        have he' := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr proper)
        rw [card_top, hk] at he'
        exact False.elim (lt_irrefl _ he')
      · exact he
    exact (Subgroup.card_ker_mul_card_range f).symm.trans (congrArg (Nat.card f.ker * ·) hr)
  · intro g hg y hy hn'
    rw [hit g y hy]
    exact mul_ne_zero (mt (v.ker hy).mp hn') (mt (hf g).mpr hg)


theorem Line.unique (h : MaxClass G p n) {i : ℕ} (hi : 2 ≤ i) (hin : i < n)
    {U V : Subgroup G} (hV : Line p i V) (hU : Nat.card G = Nat.card U * p)
    (hu : ⁅L G i,U⁆ ≤ L G (i+2)) : U = V := by
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (show ¬ (L G i : Set G) ⊆ L G (i+1) from
    (h.strictStep (by omega) hin).not_ge)
  have hle : U ≤ V := by
    intro g hg
    by_contra hn
    rw [commutator_comm] at hu
    exact hV.shift g hn z hz hz' (hu (commutator_mem_commutator hg hz))
  have eq : Nat.card U = Nat.card V :=
    Nat.eq_of_mul_eq_mul_right hp.out.pos (hU.symm.trans hV.card)
  exact hle.eq_of_not_lt (fun hlt => (card_lt_of_lt hlt).ne eq)

theorem MaxClass.adjacent (h : MaxClass G p n) (u : ℕ → Subgroup G)
    (hu : ∀ i, 2 ≤ i → i+1 < n → Line p i (u i))
    (i : ℕ) (hi : 2 ≤ i) (hn : i+2 < n) : u i = u 2 ∨ u (i+1) = u 2 := by
  induction i, hi using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ i hi ih =>
    have h2 := hu 2 le_rfl (by omega)
    have := h2.normal
    rcases ih (by omega) with e|e
    · by_cases hsmall : ⁅L G (i+1),u 2⁆ ≤ L G (i+3)
      · exact Or.inl (Line.unique h (by omega : 2 ≤ i+1) (by omega)
          (hu (i+1) (by omega) (by omega)) h2.card hsmall).symm
      right
      have he : L G (i+2) ≤ ⁅L G (i+1),u 2⁆ := by
        obtain ⟨j, _, _, eq⟩ := h.term ⁅L G (i+1),u 2⁆
          ((commutator_le_left _ _).trans (antiL (by omega)))
        rw [eq] at hsmall ⊢
        exact antiL (by by_contra! hh; exact hsmall (antiL (by omega)))
      have hprev := (hu i hi (by omega)).small
      rw [e] at hprev
      exact (Line.unique h (by omega : 2 ≤ i+2) (by omega)
        (hu (i+2) (by omega) hn) h2.card
        ((commutator_mono_left he).trans (double_step _ h2.small hi hprev))).symm
    · exact Or.inl e

theorem MaxClass.lines (h : MaxClass G p n) :
    ∃ u : ℕ → Subgroup G, ∀ i, 2 ≤ i → i+1 < n → Line p i (u i) := by
  have aux : ∀ i, ∃ U : Subgroup G, 2 ≤ i → i+1 < n → Line p i U := by
    intro i
    by_cases hgood : 2 ≤ i ∧ i+1 < n
    · obtain ⟨U,hU⟩ := h.line hgood.1 hgood.2
      exact ⟨U,fun _ _ => hU⟩
    exact ⟨⊥,fun h1 h2 => (hgood ⟨h1,h2⟩).elim⟩
  exact Classical.axiomOfChoice aux

end K1845

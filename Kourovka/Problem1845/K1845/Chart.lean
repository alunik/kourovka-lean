import K1845.Base
import K1845.CalcStep
import Mathlib.Algebra.Field.ZMod

/-! Adapted generators and coefficients of leading commutators. -/
noncomputable section
namespace K1845
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {p n : ℕ}

namespace Chart

private def axis (g x : G) : ℕ → G
  | 0 => x
  | m+1 => ⁅g,axis g x m⁆

variable [Fact p.Prime]

/-- Rescale a coordinate so that the given element has coordinate one. -/
private theorem rescale {i : ℕ} (d : Coord G p i) {x : G}
    (hx : x ∈ L G i) (hn : x ∉ L G (i+1)) : ∃ u : Coord G p i, u.val x = 1 := by
  have hu : d.val x ≠ 0 := fun h => hn ((d.ker hx).mp h)
  refine ⟨⟨fun y => (d.val x)⁻¹ * d.val y, ?_, ?_, ?_⟩, inv_mul_cancel₀ hu⟩
  · intro y z hy hz
    rw [d.mul hy hz, mul_add]
  · intro y hy
    simp only [mul_eq_zero, inv_eq_zero, hu, false_or, d.ker hy]
  · intro z
    obtain ⟨y, hy, he⟩ := d.surj (d.val x * z)
    exact ⟨y, hy, by rw [he, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]⟩

variable [Finite G]

/-- A common shifting element gives choices of generators of all the
layers from 2 through t, with coordinates normalized at these generators. -/
private theorem adapted (h : MaxClass G p n) {t : ℕ} (ht : t < n) (g : G)
    (hg : ∀ i, 2 ≤ i → i < t → ∀ z ∈ L G i, z ∉ L G (i+1) → ⁅g,z⁆ ∉ L G (i+2)) :
    ∃ (e : ℕ → G) (D : ℕ → G → ZMod p),
      (∀ i, 2 ≤ i → e (i+1) = ⁅g,e i⁆) ∧
      (∀ i, 2 ≤ i → i ≤ t → e i ∈ L G i) ∧
      (∀ i, 2 ≤ i → i ≤ t → ∃ d : Coord G p i, D i = d.val ∧ d.val (e i) = 1) := by
  obtain ⟨d₂⟩ := h.coord (i := 2) le_rfl h.big
  obtain ⟨x, hx, hx'⟩ := d₂.surj 1
  let e := fun i : ℕ => axis g x (i-2)
  have es (i : ℕ) (hi : 2 ≤ i) : e (i+1) = ⁅g,e i⁆ := by
    unfold e
    rw [show i+1-2 = i-2+1 by omega, axis]
  have em (i : ℕ) (hi : 2 ≤ i) (hit : i ≤ t) :
      e i ∈ L G i ∧ e i ∉ L G (i+1) := by
    induction i, hi using Nat.le_induction with
    | base =>
      change x ∈ L G 2 ∧ x ∉ L G (2+1)
      exact ⟨hx, fun hy => one_ne_zero (hx'.symm.trans (d₂.zero_of_next hy))⟩
    | succ i hi ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      rw [es i hi]
      exact ⟨next_mem (by omega) g h₁, hg i hi hit _ h₁ h₂⟩
  have coords (i : ℕ) (hi : 2 ≤ i ∧ i ≤ t) : ∃ d : Coord G p i, d.val (e i) = 1 := by
    obtain ⟨d⟩ := h.coord hi.1 (lt_of_le_of_lt hi.2 ht)
    exact rescale d (em i hi.1 hi.2).1 (em i hi.1 hi.2).2
  let D : ℕ → G → ZMod p := fun i =>
    if hi : 2 ≤ i ∧ i ≤ t then (coords i hi).choose.val else fun _ => 0
  refine ⟨e, D, es, fun i hi hit => (em i hi hit).1, ?_⟩
  intro i hi hit
  have hii := And.intro hi hit
  exact ⟨(coords i hii).choose, dite_eq_left hii, (coords i hii).choose_spec⟩

end Chart

/-- The leading bracket coefficients for a common shift c through the
truncation t. Only the specified triangular part of the array is used. -/
theorem chart [Finite G] [Fact p.Prime] (h : MaxClass G p n)
    {a c t : ℕ} (ha : 2 ≤ a) (ht : t < n) (g : G)
    (hg : ∀ i, 2 ≤ i → i < t → ∀ z ∈ L G i, z ∉ L G (i+1) → ⁅g,z⁆ ∉ L G (i+2))
    (hb : ∀ i j, a ≤ i → a ≤ j → ⁅L G i,L G j⁆ ≤ L G (min (t+1) (i+j+c))) :
    ∃ C : ℕ → ℕ → ZMod p, (∀ i, a ≤ i → i+i+c ≤ t → C i i = 0) ∧
      (∀ i j, a ≤ i → a ≤ j → i+j+c+1 ≤ t → C i j = C (i+1) j + C i (j+1)) ∧
      (∀ i j, a ≤ i → a ≤ j → i+j+c ≤ t →
        (C i j = 0 ↔ ⁅L G i,L G j⁆ ≤ L G (i+j+c+1))) := by
  obtain ⟨e,D,es,em,ed⟩ := Chart.adapted h ht g hg
  have bnd {i j k : ℕ} (hi : a ≤ i) (hj : a ≤ j) (hk : k ≤ t+1) (hm : k ≤ i+j+c) :
      ⁅L G i,L G j⁆ ≤ L G k := (hb i j hi hj).trans (antiL (le_min hk hm))
  refine ⟨fun i j => D (i+j+c) ⁅e i,e j⁆, ?_, ?_, ?_⟩
  · intro i hi ht'
    obtain ⟨d, hd, _⟩ := ed (i+i+c) (by omega) ht'
    change D (i+i+c) ⁅e i,e i⁆ = 0
    rw [hd, commutatorElement_self, d.one]
  · intro i j hi hj ht'
    let k := i+j+c
    have hk : 1 ≤ k := by omega
    have h0 : ⁅L G i,L G j⁆ ≤ L G k := bnd hi hj (by omega) le_rfl
    have hl : ⁅L G (i+1),L G j⁆ ≤ L G (k+1) := bnd (by omega) hj (by omega) (by omega)
    have hr : ⁅L G i,L G (j+1)⁆ ≤ L G (k+1) := bnd hi (by omega) (by omega) (by omega)
    have he : ⁅L G (i+1),L G (j+1)⁆ ≤ L G (k+2) :=
      bnd (by omega) (by omega) (by omega) (by omega)
    have ei := em i (by omega) (by omega)
    have ej := em j (by omega) (by omega)
    obtain ⟨u, hu, hu'⟩ := ed k (by omega) (by omega)
    obtain ⟨v, hv, hv'⟩ := ed (k+1) (by omega) ht'
    have h1 : ⁅(⊤ : Subgroup G),L G k⁆ ≤ L G (k+1) :=
      (L_step_left hk).symm.le
    have h2 : ⁅(⊤ : Subgroup G),L G (k+1)⁆ ≤ L G (k+2) :=
      (L_step_left (by omega : 1 ≤ k+1)).symm.le
    have step := v.derivation (by omega) (by omega) hk h0 hl hr he g ei ej
    rw [v.propRight u (by omega) h1 h2 (mem_top g)
      (h0 (commutator_mem_commutator ei ej)) (em k (by omega) (by omega)) hu',
      ← es k (by omega), hv', mul_one] at step
    change D k ⁅e i,e j⁆ =
      D ((i+1)+j+c) ⁅e (i+1),e j⁆ + D (i+(j+1)+c) ⁅e i,e (j+1)⁆
    rw [show (i+1)+j+c = k+1 by omega, show i+(j+1)+c = k+1 by omega,
      hu, hv, es i (by omega), es j (by omega)]
    exact step
  · intro i j hi hj ht'
    obtain ⟨u, _, hu'⟩ := ed i (by omega) (by omega)
    obtain ⟨v, _, hv'⟩ := ed j (by omega) (by omega)
    obtain ⟨d, hd, _⟩ := ed (i+j+c) (by omega) ht'
    have h0 : ⁅L G i,L G j⁆ ≤ L G (i+j+c) := bnd hi hj (by omega) le_rfl
    have hl : ⁅L G (i+1),L G j⁆ ≤ L G (i+j+c+1) := bnd (by omega) hj (by omega) (by omega)
    have hr : ⁅L G i,L G (j+1)⁆ ≤ L G (i+j+c+1) := bnd hi (by omega) (by omega) (by omega)
    have ei := em i (by omega) (by omega)
    have ej := em j (by omega) (by omega)
    change D (i+j+c) ⁅e i,e j⁆ = 0 ↔ _
    rw [hd, commutator_le]
    constructor
    · intro hzero x hx y hy
      apply (d.ker (h0 (commutator_mem_commutator hx hy))).mp
      rw [d.comm_formula u v (by omega) h0 hl hr hx hy ei ej hu' hv', hzero, mul_zero]
    · intro hbr
      exact d.zero_of_next (hbr _ ei _ ej)

end K1845

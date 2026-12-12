import K1845.Base
import K1845.Filter
import K1845.LongAction
import K1845.LongPowers

/-! Strict descent after a window of p+1 steps in the lower central series. -/

noncomputable section
namespace K1845
open Subgroup Long
open scoped commutatorElement

variable {G : Type*} [Group G] {p n : ℕ} [Fact p.Prime]

namespace Long

theorem window {b q : ℕ} (hb : 2 ≤ b) (hqb : b ≤ q) (hqb' : q ≤ b+1)
    {g : G} (hg : g^p ∈ L G (p+1))
    (hshift : ∀ i, q ≤ i → i < q+p → ∀ z ∈ L G i, z ∉ L G (i+1) →
      ⁅g,z⁆ ∉ L G (i+2))
    (hcomm : ⁅L G b, L G b⁆ ≤ L G (b+p+2))
    (d : Coord G p q) :
    ¬ ∀ x ∈ L G b, x^p ∈ L G (b+p+2) := by
  intro hpow
  obtain ⟨z, hz, hv⟩ := d.surj 1
  have hz' : z ∉ L G (q+1) := fun h => one_ne_zero (hv.symm.trans ((d.ker hz).mpr h))
  have hiter (r : ℕ) (hr : r ≤ p) :
      bracketIter g z r ∈ L G (q+r) ∧ bracketIter g z r ∉ L G (q+r+1) := by
    induction r with
    | zero => exact ⟨hz, hz'⟩
    | succ r ih =>
      obtain ⟨ha, hc⟩ := ih (by omega)
      rw [bracketIter]
      exact ⟨next_mem (i := q+r) (by omega) g ha, hshift (q+r) (by omega) (by omega) _ ha hc⟩
  apply (hiter p le_rfl).2
  have hle : L G (b+p+2) ≤ L G (q+p+1) := antiL (by omega)
  have hgp : ⁅g^p,z⁆ ∈ L G (q+p+1) := by
    rw [show q+p+1 = p+1+q by omega]
    exact Lmem (by omega) (by omega) hg hz
  exact bracketIter_mem (L G b) (L G (q+p+1)) (hcomm.trans hle)
    (fun x hx => hle (hpow x hx)) (antiL hqb hz) hgp

end Long

/-- A shift across p consecutive factors forces a strict change of the
derived subgroup by index b+p+1. -/
theorem long_jump [Finite G] (h : MaxClass G p n) {b m : ℕ} (hb : 2 ≤ b)
    (hm : m < n) (he : ⁅L G b, L G b⁆ = L G m) (hm2 : 2*b ≤ m)
    (hw : b+p+2 ≤ m → ∃ (g : G) (q : ℕ), b ≤ q ∧ q ≤ b+1 ∧ g^p ∈ L G (p+1) ∧
      ∀ i, q ≤ i → i < q+p → ∀ z ∈ L G i, z ∉ L G (i+1) → ⁅g,z⁆ ∉ L G (i+2)) :
    ⁅L G (b+p+1), L G (b+p+1)⁆ ≤ L G (m+1) := by
  have hmt : 2 ≤ m := by omega
  by_cases hwide : b+p+2 ≤ m
  · obtain ⟨g, q, hqb, hqb', hg, hshift⟩ := hw hwide
    obtain ⟨dq⟩ := h.coord (i := q) (by omega) (by omega)
    have hex := Long.window hb hqb hqb' hg hshift (he.le.trans (antiL hwide)) dq
    obtain ⟨dm⟩ := h.coord hmt hm
    have hcent : ⁅L G b, ⁅L G b,L G b⁆⁆ ≤ L G (m+1) := by
      rw [he, L_step_left (by omega : 1 ≤ m)]
      exact commutator_mono_left le_top
    have hpow (x : G) (hx : x ∈ ⁅L G b,L G b⁆) : x^p ∈ L G (m+1) :=
      Long.coord_pow_mem dm (he.le hx)
    obtain ⟨N, hN, hNb, hpN, hNa⟩ := Long.pow_center _ _ hcent hpow
    have : N.Normal := hN
    obtain ⟨j, _, _, hj⟩ := h.term N (hNb.trans (antiL hb))
    have hj' : j ≤ b+p+1 := by
      by_contra! hj'
      apply hex
      intro x hx
      exact (antiL (show b+p+2 ≤ j by omega)) (hj.le (hpN x hx))
    have hle : L G (b+p+1) ≤ N := (antiL hj').trans hj.ge
    exact (commutator_mono hle (antiL (by omega : b ≤ b+p+1))).trans hNa
  · exact (commL (by omega : 1 ≤ b+p+1) (by omega : 1 ≤ b+p+1)).trans (antiL (by omega))

end K1845

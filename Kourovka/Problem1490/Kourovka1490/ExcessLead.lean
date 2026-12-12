import Kourovka1490.ExcessBracket

/-! Transport of leading coefficients along a string of group elements. -/

namespace Kourovka1490.Excess

open Kourovka1489 Kourovka1489.Graded
open scoped commutatorElement

variable {G : Type*} [Group G] {p i : ℕ} {e : ℕ → G}
  {x y : G} {a : ZMod p}

theorem Lead.of_quotient_eq (h : Lead p e i x a)
    (he : QuotientGroup.mk' (gamma G (i+1)) y = QuotientGroup.mk' (gamma G (i+1)) x) :
    Lead p e i y a := by
  have hd : x⁻¹ * y ∈ gamma G (i+1) := QuotientGroup.eq.mp he.symm
  have h' := h.mul (zero_lead (p := p) (e := e) h.gen hd)
  rwa [mul_inv_cancel_left, add_zero] at h'

variable [Finite G] [Fact p.Prime]

theorem Line.exists_nonzero (h : Line p e i) (hg : IsPGroup p G)
    (hx : x ∈ gamma G i) (hn : x ∉ gamma G (i+1)) :
    ∃ a : ZMod p, a ≠ 0 ∧ Lead p e i x a := by
  obtain ⟨a,ha⟩ := h.exists_lead hg hx
  exact ⟨a, fun hz => hn (h.deep hg (hz ▸ ha)), ha⟩

theorem Lead.next (h : Lead p e i y a) (hg : IsPGroup p G)
    (hl : Line p e i) (hs : e (i+1) = ⁅e i,x⁆) : Lead p e (i+1) ⁅y,x⁆ a := by
  have he : e (i+1) ∈ gamma G (i+1) := by
    rw [hs]
    exact Subgroup.commutator_mem_commutator hl.mem (Subgroup.mem_top x)
  have h1 : Lead p e (i+1) (e (i+1)) 1 :=
    ⟨he,he,(one_smul (ZMod p) _).symm⟩
  rw [hs] at h1
  have h' := h.scale (m := i+1) (y := x) (hl.elem hg)
    (fun _ hw => Subgroup.commutator_mem_commutator hw (Subgroup.mem_top x)) h1
  rwa [mul_one] at h'

end Kourovka1490.Excess

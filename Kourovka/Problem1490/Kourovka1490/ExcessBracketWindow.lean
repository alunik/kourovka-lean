import Kourovka1490.ExcessBracket

/-!
# Leading coefficients in a finite interval

The order bound includes the endpoint M. A strict output below M leaves
one further degree available to apply the bound to a changed representative.
-/

namespace Kourovka1490.Excess

open Kourovka1489 Kourovka1489.Graded
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p B M D i j r k : ℕ} [Fact p.Prime]
  {e : ℕ → G} {c : ℕ → ℕ → ZMod p} {x g : G} {a : ZMod p}

theorem exists_window (hg : IsPGroup p G)
    (hl : ∀ i, B ≤ i → i ≤ M → Line p e i)
    (ho : ∀ i j, B ≤ i → B ≤ j → i+j+D ≤ M →
      ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+D)) :
    ∃ c, Window p e c B M D := by
  classical
  have aux (i j : ℕ) : ∃ a : ZMod p, B ≤ i → B ≤ j → i+j+D ≤ M →
      Lead p e (i+j+D) ⁅e i,e j⁆ a := by
    by_cases h : B ≤ i ∧ B ≤ j ∧ i+j+D ≤ M
    · obtain ⟨hi,hj,hm⟩ := h
      obtain ⟨a,ha⟩ := (hl (i+j+D) (by omega) hm).exists_lead hg
        (ho i j hi hj hm (Subgroup.commutator_mem_commutator
          (hl i hi (by omega)).mem (hl j hj (by omega)).mem))
      exact ⟨a,fun _ _ _ => ha⟩
    · exact ⟨0,fun hi hj hm => False.elim (h ⟨hi,hj,hm⟩)⟩
  choose c hc using aux
  exact ⟨c,hl,ho,hc⟩

theorem Window.alternating (h : Window p e c B M D) (hg : IsPGroup p G)
    (hi : B ≤ i) (hj : B ≤ j) (hm : i+j+D ≤ M) : c j i = -c i j := by
  exact (h.lines (i+j+D) (by omega) hm).unique hg
    ((h.coeff j i hj hi (by omega)).index (show j+i+D = i+j+D by omega))
    (h.coeff i j hi hj hm).swap

theorem Window.bracket_left (h : Window p e c B M D) (hg : IsPGroup p G)
    (hi : B ≤ i) (hj : B ≤ j) (hm : i+j+D < M) (hx : Lead p e i x a) :
    Lead p e (i+j+D) ⁅x,e j⁆ (a*c i j) := by
  refine hx.scale ((h.lines i hi (by omega)).elem hg) ?_ (h.coeff i j hi hj hm.le)
  intro w hw
  rw [show i+j+D+1 = i+1+j+D by omega]
  exact h.order (i+1) j (by omega) hj (by omega)
    (Subgroup.commutator_mem_commutator hw (h.lines j hj (by omega)).mem)

/-- Exactness is tested on subgroups. A vanishing coefficient on the two
chosen generators forces vanishing for all representatives. -/
theorem Window.nonzero (h : Window p e c B M D) (hg : IsPGroup p G)
    (hi : B ≤ i) (hj : B ≤ j) (hm : i+j+D < M) :
    c i j ≠ 0 ↔ ¬ ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+(D+1)) := by
  have li := h.lines i hi (by omega)
  have lj := h.lines j hj (by omega)
  have lm := h.lines (i+j+D) (by omega) hm.le
  constructor
  · intro hc hd
    apply hc
    apply lm.unique hg (h.coeff i j hi hj hm.le)
    exact zero_lead lm.mem (hd (Subgroup.commutator_mem_commutator li.mem lj.mem))
  · intro hd hc
    apply hd
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨a,ha⟩ := li.exists_lead hg hx
    obtain ⟨b,hb⟩ := lj.exists_lead hg hy
    have ht := h.bracket_left hg hi hj hm ha
    rw [hc, mul_zero] at ht
    have hdeep (w : G) (hw : w ∈ gamma G (j+1)) : ⁅w,x⁆ ∈ gamma G (i+j+D+1) := by
      rw [show i+j+D+1 = j+1+i+D by omega]
      exact h.order (j+1) i (by omega) hi (by omega)
        (Subgroup.commutator_mem_commutator hw hx)
    have hu := (hb.scale (lj.elem hg) hdeep ht.swap).swap
    rw [neg_zero, mul_zero, neg_zero] at hu
    exact lm.deep hg hu

omit [Finite G] in
private theorem cross {m l n : ℕ} {y : G} (hx : x ∈ gamma G l)
    (hy : y ∈ gamma G n) (hm : m ≤ l+n) : ⁅x,y⁆ ∈ gamma G (m+1) :=
  Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
    (show m+1 ≤ l+n+1 by omega) (cmem hx hy)

theorem Window.jacobi (h : Window p e c B M D) (hg : IsPGroup p G)
    (hi : B ≤ i) (hj : B ≤ j) (hr : B ≤ r) (hm : i+j+r+2*D < M) :
    c i j * c (i+j+D) r + c j r * c (j+r+D) i + c r i * c (r+i+D) j = 0 := by
  have hij := h.coeff i j hi hj (by omega)
  have hjr := h.coeff j r hj hr (by omega)
  have hri := h.coeff r i hr hi (by omega)
  have ta := h.bracket_left hg (i := i+j+D) (by omega) hr (by omega) hij
  have tb := (h.bracket_left hg (i := j+r+D) (by omega) hi (by omega) hjr).index
    (show j+r+D+i+D = i+j+D+r+D by omega)
  have tc := (h.bracket_left hg (i := r+i+D) (by omega) hj (by omega) hri).index
    (show r+i+D+j+D = i+j+D+r+D by omega)
  exact (h.lines (i+j+D+r+D) (by omega) (by omega)).jacobi hg ta tb tc
    (cross hij.mem hjr.mem (by omega))
    (cross hjr.mem hri.mem (by omega))
    (cross hri.mem hij.mem (by omega))

/-- Both recurrences use the same Hall–Witt projection. The middle secondary
bracket requires the excess bound at the increased indices. -/
theorem Window.recurrence (h : Window p e c B M D) (hg : IsPGroup p G)
    (hk : 1 ≤ k) (ha : a ≠ 0)
    (hf : ∀ t, B ≤ t → t+k ≤ M → ShiftAt p e g k a t)
    (hi : B ≤ i) (hj : B ≤ j) (hm : i+j+D+k < M) :
    c i j = c (i+k) j + c i (j+k) := by
  have hij := h.coeff i j hi hj (by omega)
  have hjg := (hf j hj (by omega)).basis
  have hgi := (hf i hi (by omega)).basis.swap
  have hdeep (w : G) (hw : w ∈ gamma G (i+j+D+1)) : ⁅w,g⁆ ∈ gamma G (i+j+D+k+1) := by
    rw [show i+j+D+k+1 = i+j+D+1+k by omega]
    exact (hf (i+j+D+1) (by omega) (by omega)).order w hw
  have ta := hij.scale ((h.lines (i+j+D) (by omega) (by omega)).elem hg)
    hdeep (hf (i+j+D) (by omega) (by omega)).basis
  have tb := (h.bracket_left hg (i := j+k) (by omega) hi (by omega) hjg).index
    (show j+k+i+D = i+j+D+k by omega)
  have tc := (h.bracket_left hg (i := i+k) (by omega) hj (by omega) hgi).index
    (show i+k+j+D = i+j+D+k by omega)
  have hbc : ⁅⁅e j,g⁆,⁅g,e i⁆⁆ ∈ gamma G (i+j+D+k+1) := by
    rw [show i+j+D+k+1 = j+1+(i+k)+D by omega]
    exact h.order (j+1) (i+k) (by omega) (by omega) (by omega)
      (Subgroup.commutator_mem_commutator (Subgroup.lowerCentralSeries_antitone
        (⊤ : Subgroup G) (show j+1 ≤ j+k by omega) hjg.mem) hgi.mem)
  have he := (h.lines (i+j+D+k) (by omega) hm.le).jacobi hg ta tb tc
    (cross hij.mem hjg.mem (by omega)) hbc (cross hgi.mem hij.mem (by omega))
  rw [h.alternating hg hi (show B ≤ j+k by omega) (by omega)] at he
  apply mul_left_cancel₀ ha
  linear_combination he

end Kourovka1490.Excess

import K2179.Corrections
import K2179.Types

/-!
# A single cut patch for each power of a prepared word

The label radius is chosen before the parent types and the exponent.
The cut displacement depends only on the baseline word. The patch agrees
at every cut with every allowed assignment of the selected children.
-/

namespace K2179.Patch

open K2179.Recurrence K2179.Spacing
open K2179.Stages (Alphabet Grid Values Good AtCentres)
open K2179.Charts (Line dyad)
open K2179.DyadicPL (Global)
open K2179.Localized (chart)
open K2179.Units (Parameter)
open Set

noncomputable section

variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d} {k : ℕ} {z : ℝ}

/-- The same local coordinates work across all occurrences of one type,
whether the two physical orientations coincide or are opposite. -/
structure Spec (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ))
    (T : L.Types k z) (N : ℕ) (J : Line) : Prop where
  global : Global J
  off : ∀ x : ℝ, (∀ i : L.Cut, 3*(p.D : ℝ) ≤ |x-L.cut i|) → J x = x
  at_cut : ∀ (s : L.Index → Parameter) (i : L.Cut),
    J (L.cut i) = (Barriers.eval (L.letters A G p.q s) g ^ N) (L.cut i)
  forward : ∀ {i j : L.ParentId}, T.color i = T.color j →
    ∀ x ∈ Icc (-(3*(p.D : ℝ))) ((L.radius i : ℝ) + 3*p.D),
      ∃ y, J (chart (L.anchor i) x) = chart (L.anchor i) y ∧
        J (chart (L.anchor j) x) = chart (L.anchor j) y
  inverse : ∀ {i j : L.ParentId}, T.color i = T.color j →
    ∀ x ∈ Icc (-(p.D : ℝ)) ((L.radius i : ℝ) + p.D),
      ∃ y, J.symm (chart (L.anchor i) x) = chart (L.anchor i) y ∧
        J.symm (chart (L.anchor j) x) = chart (L.anchor j) y
  bound : ∀ x : ℝ, |J x-x| ≤ 6*(p.D : ℝ)

theorem Spec.corrected_fixed {p : A.Prepared G g} {L : Selection p.P (p.D : ℝ)}
    {T : L.Types k z} {N : ℕ} {J : Line} (h : Spec p L T N J)
    (s : L.Index → Parameter) (i : L.Cut) :
    Barriers.corrected J (Barriers.eval (L.letters A G p.q s) g) N (L.cut i) = L.cut i := by
  change J.symm ((Barriers.eval (L.letters A G p.q s) g ^ N) (L.cut i)) = L.cut i
  rw [← h.at_cut s i, J.symm_apply_apply]

/-- A rule on a midpoint interval gives equality of the output coordinates
in the physical anchor charts, including their closed endpoints. -/
theorem anchor_match {P : ℤ → Prop} {D R M : ℝ} {L : Selection P D}
    (T : L.Types k z) {J : Line}
    (hr : ∀ i, (L.radius i : ℝ)/2 ≤ R)
    (h : AtCentres (fun _ => J) (R+M) k)
    {i j : L.ParentId} (e : T.color i = T.color j) (x : ℝ)
    (hx : x ∈ Icc (-M) ((L.radius i : ℝ) + M)) :
    ∃ y, J (chart (L.anchor i) x) = chart (L.anchor i) y ∧
      J (chart (L.anchor j) x) = chart (L.anchor j) y := by
  have ht : |x-(L.radius i : ℝ)/2| ≤ R+M :=
    abs_le.mpr ⟨by linarith [hx.1,hr i],by linarith [hx.2,hr i]⟩
  let t := x - (L.radius i : ℝ)/2
  have hw := h.oriented (a := i.val) (b := j.val) (T.parent_word e) ht
  refine ⟨Stages.unframe i.val (J (Stages.frame i.val t)) + (L.radius i : ℝ)/2,?_,?_⟩
  · rw [L.chart_anchor,L.chart_anchor,add_sub_cancel_right,Stages.frame_unframe]
  · rw [L.chart_anchor,L.chart_anchor,← T.radius_eq e,add_sub_cancel_right]
    exact hw

theorem half_bound {P : ℤ → Prop} {D : ℝ} (L : Selection P D) :
    ∃ R : ℝ, ∀ i, (L.radius i : ℝ)/2 ≤ R := by
  obtain ⟨n,hn⟩ := L.cuts.frequent.radius_bound
  refine ⟨(n : ℝ)/2,fun i => ?_⟩
  have h := hn _ _ (L.parent i).2
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show L.radius i ≤ (n : ℤ) by omega)) (by norm_num)

variable (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ))

def baseline : Line := Barriers.eval (L.letters A G p.q (L.read p.q)) g

theorem baseline_rule : Baseline.Rule ternary (baseline p L) := by
  have good : Good G := ⟨p.P,p.r,p.R,p.tiling⟩
  rw [baseline,L.letters_base]
  exact Baseline.Rule.eval (F := A.signed G p.q)
    (Baseline.Rule.signed (F := fun i : Fin A.d × Bool => A.tuple G p.q i.1)
      (fun i => A.tuple_rule good p.regular i.1) (fun i => !i.2)) g

theorem family (N : ℕ) : Corrections.Family p.D L.cut (baseline p L ^ N) :=
  Corrections.of_setup (Spacing.prepared p L) N (by simp) L.cut_dyadic L.cuts_spaced
    (fun i _ => L.letters_dyadic A G p.q (L.read p.q) i)

/-- A concrete patch, independent of the type refinement. -/
def patch (N : ℕ) : Line := (family p L N).J (Corrections.signs L)

theorem patch_bound (N : ℕ) (x : ℝ) : |patch p L N x - x| ≤ 6 * (p.D : ℝ) :=
  (family p L N).bound _ _

theorem patch_at_cut (N : ℕ) (s : L.Index → Parameter) (i : L.Cut) :
    patch p L N (L.cut i) = (Barriers.eval (L.letters A G p.q s) g ^ N) (L.cut i) := by
  have h₀ : |L.cut i-L.cut i| ≤ (p.D : ℝ) := by simp
  have h := (Spacing.prepared p L).at_cut (L.far i) h₀ (L.read p.q) s
  exact ((family p L N).at_cut (Corrections.signs L) i).trans (h.natPower N)

theorem patch_windows (M : ℝ) :
    ∃ r : ℕ, ∀ N : ℕ, Baseline.RuleAt ternary (patch p L N) M r := by
  obtain ⟨r,hr⟩ := (baseline_rule p L).windows (2*p.D)
  obtain ⟨a,ha⟩ := exists_nat_gt (2*M + 6*p.D)
  refine ⟨max L.s r + a,?_⟩
  exact Corrections.selection_powers L (family p L) hr
    ((Spacing.prepared p L).orbit (L.read p.q)) ha.le

/-- Choose the tested label radius before the working window, parent
refinement or power. The six-radius buffer accounts for inverse inputs. -/
theorem patch_spec :
    ∃ k : ℕ, ∀ k' ≥ k, ∀ z : ℝ, ∀ T : L.Types k' z, ∀ N : ℕ,
      Spec p L T N (patch p L N) := by
  obtain ⟨R,hR⟩ := half_bound L
  obtain ⟨k,hk⟩ := patch_windows p L (6 * (p.D : ℝ) + (R + p.D))
  refine ⟨k,?_⟩
  intro k' hk' z T N
  have he : AtCentres (fun _ => patch p L N) (6 * (p.D : ℝ) + (R + p.D)) k' :=
    (hk N).enlarge hk'
  have h₁ := he.restrict (show R + 3 * (p.D : ℝ) ≤ 6 * (p.D : ℝ) + (R + p.D) by
    linarith [L.pos])
  have h₂ := he.inv (fun _ => patch_bound p L N)
  refine ⟨(family p L N).global _,fun _ hx => (family p L N).off _ hx,
    patch_at_cut p L N,?_,?_,patch_bound p L N⟩
  · exact fun h => anchor_match T hR h₁ h
  · exact fun h => anchor_match T hR h₂ h

theorem package :
    ∃ k : ℕ, ∀ k' ≥ k, ∀ z : ℝ, ∀ T : L.Types k' z, ∀ N : ℕ,
      ∃ J : Line, Spec p L T N J := by
  obtain ⟨k,hk⟩ := patch_spec p L
  exact ⟨k,fun k' hk' z T N => ⟨patch p L N,hk k' hk' z T N⟩⟩

#print axioms Spec.corrected_fixed
#print axioms patch_at_cut
#print axioms patch_windows
#print axioms patch_spec
#print axioms package

end

end K2179.Patch

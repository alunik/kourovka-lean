import K2179.Propagation
import K2179.Patch
import K2179.Pieces

/-!
# A common correction, finite splitting and propagation on each parent

One radius works for all exponents. The correction is independent of the
chosen parameters. Each corrected map respects the parent cuts, and
its action in a parent chart only uses the type and the two local values.
-/

namespace K2179.Transmission

open K2179.Spacing K2179.Stages
open K2179.Charts (Line)
open K2179.Units (Parameter)
open K2179.Localized (chart)

noncomputable section

variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d} {k : ℕ} {z : ℝ}

structure Delivery (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ))
    (T : L.Types k z) (N : ℕ) (J : Line) : Prop where
  spec : Patch.Spec p L T N J
  split : ∀ s : L.Index → Parameter, ∃ y,
    T.Split J (Barriers.corrected J (Barriers.eval (L.letters A G p.q s) g) N) y
  propagate : ∀ i j : L.ParentId, T.color i = T.color j →
    ∀ s s' : L.Index → Parameter, (∀ b : Bool, s (i,b) = s' (j,b)) →
    ∀ x : ℝ, 0 ≤ x → x ≤ (L.radius i : ℝ) → ∃ y : ℝ,
      Barriers.corrected J (Barriers.eval (L.letters A G p.q s) g) N
        (chart (L.anchor i) x) = chart (L.anchor i) y ∧
      Barriers.corrected J (Barriers.eval (L.letters A G p.q s') g) N
        (chart (L.anchor j) x) = chart (L.anchor j) y

variable {p : A.Prepared G g} {L : Selection p.P (p.D : ℝ)}
variable {T : L.Types k z} {N : ℕ} {J : Line}

theorem edges (h : Patch.Spec p L T N J) (i : L.Cut) :
    J (L.boundary i).lo = (L.boundary i).lo ∧ J (L.boundary i).hi = (L.boundary i).hi := by
  have he (x : ℝ) (hx : |x - L.cut i| = 3 * (p.D : ℝ)) : J x = x := by
    apply h.off
    intro j
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · linarith [L.cut_gap i j hij,le_abs_self (x-L.cut i),neg_le_abs (x-L.cut j)]
    · rw [← show i = j from Subtype.ext hij,hx]
    · linarith [L.cut_gap j i hij,neg_le_abs (x-L.cut i),le_abs_self (x-L.cut j)]
  constructor
  · apply he
    change |L.cut i - 3 * (p.D : ℝ) - L.cut i| = _
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  · apply he
    change |L.cut i + 3 * (p.D : ℝ) - L.cut i| = _
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]

theorem split (h : Patch.Spec p L T N J) (s : L.Index → Parameter) :
    ∃ y, T.Split J (Barriers.corrected J (Barriers.eval (L.letters A G p.q s) g) N) y := by
  apply T.split _ _ (h.corrected_fixed s) (edges h)
  intro x hx
  apply h.off
  intro i
  by_contra! hn
  obtain ⟨l,r⟩ := abs_lt.mp hn
  apply hx i
  change L.cut i - 3 * (p.D : ℝ) ≤ x ∧ x ≤ L.cut i + 3 * (p.D : ℝ)
  constructor <;> linarith

theorem package (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ)) :
    ∃ k : ℕ, ∀ k' ≥ k, ∀ z : ℝ, ∀ T : L.Types k' z, ∀ N : ℕ,
      ∃ J : Line, Delivery p L T N J := by
  obtain ⟨r,hr⟩ := Patch.package p L
  obtain ⟨u,hu⟩ := propagation p L
  refine ⟨max r u,?_⟩
  intro k' hk' z T N
  obtain ⟨J,hJ⟩ := hr k' ((le_max_left _ _).trans hk') z T N
  refine ⟨J,hJ,split hJ,?_⟩
  intro i j e s s' h x hx hx'
  obtain ⟨v,ei,ej,hv⟩ := hu k' ((le_max_right _ _).trans hk') z T i j e s s' h N x hx hx'
  have hv' : v ∈ Set.Icc (-(p.D : ℝ)) ((L.radius i : ℝ) + p.D) := by
    obtain ⟨l,r'⟩ := abs_le.mp hv
    constructor <;> linarith
  obtain ⟨y,fi,fj⟩ := hJ.inverse e v hv'
  refine ⟨y,?_,?_⟩
  · change J.symm ((Barriers.eval (L.letters A G p.q s) g ^ N) (chart (L.anchor i) x)) = _
    rw [ei,fi]
  · change J.symm ((Barriers.eval (L.letters A G p.q s') g ^ N) (chart (L.anchor j) x)) = _
    rw [ej,fj]

#print axioms edges
#print axioms split
#print axioms package

end
end K2179.Transmission

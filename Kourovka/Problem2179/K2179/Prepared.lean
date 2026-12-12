import K2179.Repeat
import K2179.Tests
import K2179.Periodic

/-! A moving word actually admits an equivariant dyadic test assignment
and uniform witnesses. Every signed letter has displacement at most 4. -/
namespace K2179.Stages.Alphabet
open K2179.Recurrence
noncomputable section
variable (A : Alphabet) {G : Grid} {g : K2179.Word A.d}

theorem budget (G : Grid) (q : Values) (g : K2179.Word A.d) :
    Barriers.Budget (A.signed G q) g (g.length * 4) :=
  Barriers.budget_signed _ (by norm_num : (0 : ℝ) ≤ 4)
    (fun i _ => A.movement G q i.1) le_rfl

theorem moving (G : Grid) (q : Values) (g : K2179.Word A.d)
    (h : K2179.eval (A.tuple G q) g ≠ 1) :
    ∃ r, FinitePieces r ∧ Regular r ∧ ∃ x, Barriers.eval (A.signed G r) g x ≠ x := by
  obtain ⟨Y,hy,hY⟩ := A.tests G q g h
  obtain ⟨p,hp,he⟩ := Tests.interpolate_finset G q Y hy
  obtain ⟨r,hr,he',hw⟩ := repeat_tests G p hp Y
  exact ⟨r,hr,hw,hY r (fun y h => (he' y h).trans (he y h))⟩

structure Prepared (G : Grid) (g : K2179.Word A.d) where
  P : ℤ → Prop
  r : ℕ
  R : ℕ
  tiling : Tiling G P r R
  q : Values
  finite : FinitePieces q
  regular : Regular q
  H : ℝ
  pos : 0 < H
  witnesses : Barriers.Witnesses (A.signed G q) g H
  M : ℕ
  widths : ∀ a b : ℤ, Next P a b → b - a ≤ 2 * (M : ℤ)
  D : ℕ
  margin : (M : ℝ) + 4 * H + g.length * 4 < D

theorem prepare (good : Good G) (hm : ∃ q, K2179.eval (A.tuple G q) g ≠ 1) :
    Nonempty (A.Prepared G g) := by
  obtain ⟨q,hq⟩ := hm
  obtain ⟨r,hr,hw,x,hx⟩ := A.moving G q g hq
  have h := A.witnesses_at good hw (w := g) (x := x)
    (by rw [← A.signed_value]; exact hx)
  obtain ⟨H,hH,he⟩ := h
  obtain ⟨P,k,l,t⟩ := good
  obtain ⟨K,hK,hM⟩ := t.cuts.frequent.bounded_gaps
  let M := K.toNat
  obtain ⟨D,hD⟩ := exists_nat_gt ((M : ℝ) + 4 * H + g.length * 4)
  refine ⟨⟨P,k,l,t,r,hr,hw,H,hH,he,M,?_,D,hD⟩⟩
  intro a b h
  have := hM a b h
  unfold M
  omega

theorem Prepared.radius_pos {A : Alphabet} {g : K2179.Word A.d} (p : A.Prepared G g) :
    0 < (p.D : ℝ) := by
  have hm : 0 ≤ (p.M : ℝ) := by positivity
  have hg : 0 ≤ (g.length : ℝ) := by positivity
  linarith [p.margin,p.pos]

#print axioms moving
#print axioms prepare
end
end K2179.Stages.Alphabet

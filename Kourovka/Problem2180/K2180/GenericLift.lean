import K2180.GenericLocal
import K2180.RecursionLift

/-! The square form of a trace can be lifted using only positive arrows
and composition. In particular no inverse-closure hypothesis is required. -/
noncomputable section
namespace K2180.Generic.Fibers
open Set History Recursion

variable {I : Type} {d : ℕ} {L L' : Fibers I d} {s t : Tuple d}
  {H : I → ℤ} {q q' : I → K2180.Line} {W : Set I} {w : Word d}
  {E : Enlargement}

lemma step_square (A X Y : K2180.Line) (c e : Recursion.Chart) :
    (∀ u, A (c u) = e ((Y * X⁻¹) u)) ↔ (∀ u, A (c (X u)) = e (Y u)) := by
  constructor
  · intro h u
    rw [h]
    change e (Y (X.symm (X u))) = _
    rw [OrderIso.symm_apply_apply]
  · intro h u
    have he := h (X.symm u)
    rw [OrderIso.apply_symm_apply] at he
    exact he

lemma Along.squares (h : L.Along s w W H q) (i : I) (hi : i ∈ W)
    (a : Letter d) (u v : Word d) (he : w = u ++ a :: v) (z : ℝ) :
    signed s a (L.box (L.walk v i) ((q i ^ H (L.walk v i)) z)) =
      L.box (L.turn a (L.walk v i)) ((q i ^ H (L.turn a (L.walk v i))) z) := by
  apply (step_square _ _ _ _ _).mp
  simpa only [zpow_sub] using h i hi a u v he

lemma maps_height (c e : Recursion.Chart) {A A' : K2180.Line}
    (hc : E.maps c e) (ha : E.maps A A') (n : ℤ) (hn : n = 0 ∨ n = 1) :
    E.maps (fun u => c ((A ^ n) u)) (fun u => e ((A' ^ n) u)) := by
  rcases hn with rfl | rfl
  · simp only [zpow_zero]
    exact hc
  · simp only [zpow_one]
    exact E.comp hc ha

lemma lift_signed_square {b : Letter d} {g k g' k' : ℝ → ℝ}
    (hs : ∀ j, E.maps (s j) (t j)) (hg : E.maps g g') (hk : E.maps k k')
    (h : ∀ u, signed s b (g u) = k u) :
    ∀ u, signed t b (g' u) = k' u := by
  rcases b with ⟨j,_|_⟩
  · have h' : ∀ u, g u = s j (k u) := fun u => (s j).symm_apply_eq.mp (h u)
    exact fun u => (t j).symm_apply_eq.mpr (Enlargement.agree hg (E.comp (hs j) hk) h' u)
  · exact Enlargement.agree (E.comp (hs j) hg) hk h

def enlarged (L : Fibers I d) (box : I → Recursion.Chart)
    (hm : ∀ i, E.maps (L.box i) (box i)) : Fibers I d where
  box := box
  sep := Enlargement.sep hm L.sep
  act := L.act

lemma enlarged_walk (L : Fibers I d) (box : I → Recursion.Chart)
    (hm : ∀ i, E.maps (L.box i) (box i)) (v : Word d) :
    (L.enlarged box hm).walk v = L.walk v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [walk,walk,ih]
    rfl

theorem Along.enlarged {box : I → Recursion.Chart}
    (h : L.Along s w W H q) (hb : ∀ i, E.maps (L.box i) (box i))
    (hs : ∀ a, E.maps (s a) (t a)) (hq : ∀ i, E.maps (q i) (q' i))
    (height : ∀ i, H i = 0 ∨ H i = 1) :
    (L.enlarged box hb).Along t w W H q' := by
  intro i hi a u v he
  rw [enlarged_walk, zpow_sub]
  apply (step_square _ _ _ _ _).mpr
  exact lift_signed_square (b := a) hs
    (maps_height _ _ (hb (L.walk v i)) (hq i) _ (height _))
    (maps_height _ _ (hb (L.turn a (L.walk v i))) (hq i) _ (height _))
    (h.squares i hi a u v he)

theorem Shields.enlarged {M : Letter d → Set I} {box : I → Recursion.Chart}
    (h : L.Shields w W M) (hb : ∀ i, E.maps (L.box i) (box i)) :
    (L.enlarged box hb).Shields w W M := by
  intro a u v he i
  rw [enlarged_walk]
  exact h a u v he i

end K2180.Generic.Fibers

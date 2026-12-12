import K1618.ShiftGroup

/-! Upper and lower bounds on the derived series via the base of the semidirect product. -/

noncomputable section
namespace K1618.Shift
open SemidirectProduct
open scoped commutatorElement

variable {W G Y Q : Type} [Group W] [Group G] [Group Y] [Group Q]

/-- If the image of the first derived subgroup lands in the image of W,
the same inclusion follows at each higher step. -/
theorem upper_image (f : G →* Y) (e : W →* Y)
    (h : (Subgroup.derivedSeries G 1).map f ≤ (⊤ : Subgroup W).map e) (i : ℕ) :
    (Subgroup.derivedSeries G (i + 1)).map f ≤ (Subgroup.derivedSeries W i).map e := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ G, Subgroup.derivedSeries_succ W, Subgroup.map_commutator,
      Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

/-- Every commutator in the semidirect product has trivial cyclic coordinate. -/
theorem first_image {δ : MulAut W} (f : G →* Ambient δ) :
    (Subgroup.derivedSeries G 1).map f ≤ (⊤ : Subgroup W).map inl := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  have hh : (⁅a,b⁆).right = 1 := by
    change rightHom ⁅a,b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  refine Subgroup.mem_map.mpr ⟨(⁅a,b⁆).left, Subgroup.mem_top _, ?_⟩
  simpa only [hh, map_one, mul_one] using inl_left_mul_inr_right ⁅a,b⁆

theorem upper {δ : MulAut W} (f : G →* Ambient δ) (hf : Function.Injective f)
    {i : ℕ} (hw : Subgroup.derivedSeries W i = ⊥) : Subgroup.derivedSeries G (i + 1) = ⊥ := by
  have hh := upper_image f inl (first_image f) i
  rw [hw, Subgroup.map_bot] at hh
  apply Subgroup.map_injective hf
  rw [Subgroup.map_bot]
  exact le_bot_iff.mp hh

/-- The preimage in W of the first derived subgroup of G, and its successors. -/
def layer (f : G →* Y) (e : W →* Y) (i : ℕ) : Subgroup W :=
  ((Subgroup.derivedSeries G (i+1)).map f).comap e

theorem layer_succ (f : G →* Y) (e : W →* Y) (i : ℕ) :
    ⁅layer f e i, layer f e i⁆ ≤ layer f e (i+1) := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change e ⁅x,y⁆ ∈ (Subgroup.derivedSeries G (i+1+1)).map f
  rw [map_commutatorElement, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_comap.mp hx) (Subgroup.mem_comap.mp hy)

/-- Surjectivity on the first layer supplies lifts on all successive layers. -/
theorem lower_image (f : G →* Y) (e : W →* Y) (q : W →* Q)
    (h : (layer f e 0).map q = ⊤) (i : ℕ) :
    Subgroup.derivedSeries Q i ≤ (layer f e i).map q := by
  induction i with
  | zero => rw [h]; exact le_top
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ]
    apply (Subgroup.commutator_mono ih ih).trans
    rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono (layer_succ f e i)

end K1618.Shift

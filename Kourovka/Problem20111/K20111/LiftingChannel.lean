import K20111.LiftingSplit

/-! The two successive decompositions used by the four triples in the lift. -/
noncomputable section
open MvPowerSeries
namespace K20111.Lifting

def Piece (i j : Bool) (p D : ℕ) (r : ℕ) (v : V) : Prop :=
  ∃ H : R, O (D+r-p) H ∧ v = vec j (X i ^ p * H)

def Component (j : Bool) (D r : ℕ) (v : V) : Prop :=
  ∃ f : R, O (D+r) f ∧ v = vec j f

theorem decompose_component {D p q : ℕ} (h : p+q ≤ D) (j : Bool)
    (r : ℕ) (v : V) (hv : Component j D r v) :
    ∃ x y : V, Piece false j p D r x ∧ Piece true j q D r y ∧ v = x+y := by
  obtain ⟨f, hf, rfl⟩ := hv
  obtain ⟨a, b, ha, hb, hsum⟩ := lift_split (p := p) (q := q) hf (by omega)
  refine ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
  rw [hsum]
  funext z
  simp only [vec, Pi.add_apply]
  split <;> simp

theorem decompose_pair {D : ℕ} (r : ℕ) (v : V) (hv : Deep (D+r) v) :
    ∃ x y : V, Component false D r x ∧ Component true D r y ∧ v = x+y := by
  refine ⟨_, _, ⟨v false, hv false, rfl⟩, ⟨v true, hv true, rfl⟩, ?_⟩
  funext j
  cases j <;> simp [vec]

end K20111.Lifting

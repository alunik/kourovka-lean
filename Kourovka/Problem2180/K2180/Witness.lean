import K2180.Cover

/-! Opposite movement witnesses with all their letter positions in a prescribed set. -/
noncomputable section
namespace K2180.Witness
open Set History
open K2179.Barriers (Witnesses Inside Matches)

variable {d : ℕ} {s t : Tuple d} {w : Word d} {H : ℝ} {S T : Set ℝ} {L : Cover}

def Moves (s : Tuple d) (w : Word d) (S : Set ℝ) : Prop :=
  ∃ x y, Inside (signed s) w x S ∧ Inside (signed s) w y S ∧
    eval s w x < x ∧ y < eval s w y

theorem recurrent (h : Witnesses (signed s) w H) (a : ℝ) : Moves s w (Icc a (a + H)) := by
  unfold Moves
  rw [apply_eval]
  exact h a

theorem Moves.mono (h : Moves s w S) (e : S ⊆ T) : Moves s w T := by
  obtain ⟨x,y,hx,hy,l,r⟩ := h
  exact ⟨x,y,fun p q hq => e (hx p q hq),fun p q hq => e (hy p q hq),l,r⟩

theorem Moves.change (h : Moves s w S) (e : Matches (signed s) (signed t) w S) :
    Moves t w S := by
  have pass {x : ℝ} (inside : Inside (signed s) w x S) : Inside (signed t) w x S := by
    intro p q hpq
    rw [← inside.transfer_suffix e p q hpq]
    exact inside p q hpq
  have same {x : ℝ} (inside : Inside (signed s) w x S) : eval s w x = eval t w x := by
    rw [apply_eval, apply_eval]
    exact inside.transfer e
  obtain ⟨x,y,hx,hy,l,r⟩ := h
  exact ⟨x,y,pass hx,pass hy,(same hx).symm.trans_lt l,r.trans_eq (same hy)⟩

theorem Moves.above (h : Moves s w S) (e : L.Marks s t) : Moves t w (L.π ⁻¹' S) := by
  have pass {x : ℝ} (inside : Inside (signed s) w (L.π x) S) :
      Inside (signed t) w x (L.π ⁻¹' S) := by
    intro p q hpq
    have k := L.proj (e.eval_map q) x
    rw [apply_eval,apply_eval] at k
    change L.π (Correction.run (signed t) q x) ∈ S
    rw [k]
    exact inside p q hpq
  obtain ⟨x,y,hx,hy,l,r⟩ := h
  obtain ⟨a,rfl⟩ := L.onto x
  obtain ⟨b,rfl⟩ := L.onto y
  refine ⟨a,b,pass hx,pass hy,?_,?_⟩
  · exact lt_of_not_ge fun he => l.not_ge ((L.mono he).trans_eq (L.proj (e.eval_map w) a))
  · exact lt_of_not_ge fun he => r.not_ge ((L.proj (e.eval_map w) b).symm.trans_le (L.mono he))

#print axioms Moves.above
end K2180.Witness

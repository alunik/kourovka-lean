import Kourovka1489.Variation

/-!
# Correcting a lift one lower central step at a time

Each internal singleton transition is used only through surjectivity.
Changing the lift by a deeper element preserves the final bracket.
-/

namespace Kourovka1489.Variation

open scoped commutatorElement

universe u

variable {Q : Type u} [Group Q] {x y z : Q} {i j g p : ℕ}

/-- A correction on the right changes the commutator by the desired
factor modulo the next term. -/
theorem correct_step {s : ℕ} {v : Q} (hv : v ∈ gamma Q s)
    (h : ⁅v, x⁆ / ⁅y, x⁆⁻¹ ∈ gamma Q (s+2)) :
    ⁅y*v, x⁆ ∈ gamma Q (s+2) := by
  have h₁ : ⁅v, x⁆ ∈ gamma Q (s+1) :=
    Subgroup.commutator_mem_commutator hv (Subgroup.mem_top x)
  have h₂ : ⁅y, ⁅v, x⁆⁆ ∈ gamma Q (s+2) := by
    rw [← commutatorElement_inv]
    exact (gamma Q (s+2)).inv_mem
      (Subgroup.commutator_mem_commutator h₁ (Subgroup.mem_top y))
  rw [div_inv_eq_mul] at h
  have he := (gamma Q (s+2)).mul_mem h₂ h
  rw [commutatorElement_def y ⁅v, x⁆, ← mul_assoc, inv_mul_cancel_right,
    ← commutatorElement_mul_left_eq_conj_mul] at he
  exact he

/-- Starting with a lift whose bracket with x vanishes in the next layer,
one can arrange that the bracket belongs to the last layer. -/
theorem correct_lift (hij : i+2 ≤ j) (hstart : ⁅y, x⁆ ∈ gamma Q (i+2))
    (hsteps : ∀ s, i < s → s+1 < j → ∀ t ∈ gamma Q (s+1),
      ∃ v ∈ gamma Q s, ⁅v, x⁆ / t ∈ gamma Q (s+2)) :
    ∃ u ∈ gamma Q (i+1), ⁅y*u, x⁆ ∈ gamma Q j := by
  have aux (s : ℕ) (hs : i+1 ≤ s) (hsj : s < j) :
      ∃ u ∈ gamma Q (i+1), ⁅y*u, x⁆ ∈ gamma Q (s+1) := by
    induction s, hs using Nat.le_induction with
    | base => exact ⟨1, (gamma Q (i+1)).one_mem, by rwa [mul_one]⟩
    | succ s hs ih =>
      obtain ⟨u, hu, hcomm⟩ := ih (by omega)
      obtain ⟨v, hv, he⟩ := hsteps s hs hsj _ ((gamma Q (s+1)).inv_mem hcomm)
      refine ⟨u*v, (gamma Q (i+1)).mul_mem hu
        (Subgroup.lowerCentralSeries_antitone _ hs hv), ?_⟩
      rw [← mul_assoc]
      exact correct_step hv he
  have h := aux (j-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)] at h

/-- At the last layer, varying x cancels the remaining commutator. -/
theorem cancel_last (hj : j = i+g+1) (hfin : gamma Q (j+1) = ⊥)
    {u : Q} (hu : u ∈ gamma Q (i+1)) (hcomm : ⁅y*u, x⁆ ∈ gamma Q j)
    (hlast : ∀ t ∈ gamma Q j, ∃ z ∈ gamma Q g, ⁅y, z⁆ = t) :
    ∃ z ∈ gamma Q g, y*u ∈ Subgroup.centralizer {x*z} := by
  obtain ⟨z, hz, he⟩ := hlast _ ((gamma Q j).inv_mem hcomm)
  have huz : ⁅u, z⁆ = 1 := by
    have h := Power.gamma_comm Q (i+1) g (Subgroup.commutator_mem_commutator hu hz)
    rwa [show i+1+g+1 = j+1 by omega, hfin, Subgroup.mem_bot] at h
  have hcent : gamma Q j ≤ Subgroup.center Q :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hfin
  have hx := Subgroup.mem_center_iff.mp (hcent hcomm) x
  refine ⟨z, hz, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  apply commutatorElement_eq_one_iff_commute.mp
  rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_mul_left_eq_conj_mul y u z,
    huz, mul_one, mul_inv_cancel, one_mul, he, ← hx, mul_inv_cancel_right, mul_inv_cancel]


/-- The group variation argument. The depth-g variation preserves the
centralizer intersection, but the corrected lift centralizes a variation
and is outside that intersection. -/
theorem impossible [Finite Q] (hp : p.Prime) (hQ : IsPGroup p Q)
    (hi : 1 ≤ i) (hg : 1 ≤ g) (hj : j = i+g+1)
    (hfin : gamma Q (j+1) = ⊥) (hcard : Nat.card (gamma Q j) = p^2)
    (hcase : width Q p 0 = 3 ∨ ∃ D, 1 ≤ D ∧ D < g ∧ width Q p D = 2)
    (hx : x ∉ gamma Q 1) (hc : Nat.card (Subgroup.centralizer {x}) ≤ p^3)
    (hy : y ∈ gamma Q i) (hyn : y ∉ gamma Q (i+1))
    (hstart : ⁅y, x⁆ ∈ gamma Q (i+2))
    (hsteps : ∀ s, i < s → s+1 < j → ∀ t ∈ gamma Q (s+1),
      ∃ v ∈ gamma Q s, ⁅v, x⁆ / t ∈ gamma Q (s+2))
    (hlast : ∀ t ∈ gamma Q j, ∃ z ∈ gamma Q g, ⁅y, z⁆ = t) : False := by
  obtain ⟨u, hu, hcomm⟩ := correct_lift (by omega) hstart hsteps
  obtain ⟨z, hz, hcentral⟩ := cancel_last hj hfin hu hcomm hlast
  have hi₁ : gamma Q i ≤ gamma Q 1 := Subgroup.lowerCentralSeries_antitone _ hi
  have hi₂ : gamma Q (i+1) ≤ gamma Q i :=
    Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)
  have hder := hi₁ ((gamma Q i).mul_mem hy (hi₂ hu))
  have hvar := (variation hp hQ hg (by omega) hfin hcard hcase hx hc hz).2.2
  have hmem : y*u ∈ gamma Q j := by
    rw [← hvar]
    exact ⟨hcentral, hder⟩
  have hle : gamma Q j ≤ gamma Q (i+1) := Subgroup.lowerCentralSeries_antitone _ (by omega)
  have h := (gamma Q (i+1)).mul_mem (hle hmem) ((gamma Q (i+1)).inv_mem hu)
  rw [mul_inv_cancel_right] at h
  exact hyn h

end Kourovka1489.Variation

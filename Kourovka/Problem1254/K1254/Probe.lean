import K1254.Pair
import K1254.Abelian
import K1254.Fix

namespace K1254

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- Two terms detecting the positive and negative parts of a difference, simultaneously
for every assignment. -/
structure Probe (Φ : CSub (Gr Idx) ≃o CSub A) (x y : A) where
  pos : T Idx
  neg : T Idx
  pos_nn : ∀ w, 0 ≤ pos.eval w
  neg_nn : ∀ w, 0 ≤ neg.eval w
  disj : ∀ w, pos.eval w ⊓ neg.eval w = 0
  pos_mem : ∀ w, Fix (pos.eval w) ↔ (x-y) ⊔ 0 ∈ (Φ (stab w)).1
  neg_mem : ∀ w, Fix (neg.eval w) ↔ (y-x) ⊔ 0 ∈ (Φ (stab w)).1

private theorem probe_exists (Φ : CSub (Gr Idx) ≃o CSub A) (x y : A) :
    Nonempty (Probe Φ x y) := by
  obtain ⟨u, hu, hpu⟩ := transfer Φ.symm ((x-y) ⊔ 0) le_sup_right
  obtain ⟨v, hv, hmv⟩ := transfer Φ.symm ((y-x) ⊔ 0) le_sup_right
  have hnn := le_inf hu hv
  have hp : ∀ M : CSub A, (x-y) ⊔ 0 ∈ M.1 → Φ (principal (u ⊓ v)) ≤ M := by
    intro M h
    apply Φ.le_symm_apply.mp
    exact (principal_mono hnn inf_le_left).trans ((principal_le u _).mpr ((hpu M).mp h))
  have hm : ∀ M : CSub A, (y-x) ⊔ 0 ∈ M.1 → Φ (principal (u ⊓ v)) ≤ M := by
    intro M h
    apply Φ.le_symm_apply.mp
    exact (principal_mono hnn inf_le_right).trans ((principal_le v _).mpr ((hmv M).mp h))
  have hzero := pm_disjoint x y (Φ (principal (u ⊓ v))) hp hm
  have hle : Φ (principal (u ⊓ v)) ≤ Φ (principal 0) := by
    intro a ha
    rw [hzero a ha]
    exact (Φ (principal 0)).1.zero_mem
  have htriv : u ⊓ v ∈ (principal 0).1 :=
    (principal_le _ _).mp (Φ.le_iff_le.mp hle)
  have hd : u ⊓ v = 0 := by
    obtain ⟨n, hn⟩ := (show ∃ n : ℕ, |u ⊓ v| ≤ n • |(0 : Gr Idx)| from htriv)
    rw [abs_of_nonneg hnn, abs_zero, nsmul_zero] at hn
    exact le_antisymm hn hnn
  obtain ⟨s, hs⟩ := (show ∃ s : T Idx, s.eval = u.1 from u.2)
  obtain ⟨t, ht⟩ := (show ∃ t : T Idx, t.eval = v.1 from v.2)
  refine ⟨⟨s, t, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w
    rw [hs]
    exact hu w
  · intro w
    rw [ht]
    exact hv w
  · intro w
    rw [hs, ht]
    exact congrArg (fun a : Gr Idx => a.1 w) hd
  · intro w
    rw [hs]
    have h := (hpu (Φ (stab w))).symm
    rw [Φ.symm_apply_apply] at h
    exact h
  · intro w
    rw [ht]
    have h := (hmv (Φ (stab w))).symm
    rw [Φ.symm_apply_apply] at h
    exact h

noncomputable def probe (Φ : CSub (Gr Idx) ≃o CSub A) (x y : A) : Probe Φ x y :=
  Classical.choice (probe_exists Φ x y)

end K1254


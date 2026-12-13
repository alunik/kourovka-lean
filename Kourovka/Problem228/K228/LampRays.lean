import K228.LampAut
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Iterate
import Mathlib.Algebra.Order.Group.Basic

namespace K228

variable {X G : Type*} [LinearOrder X] [Group G]

/-- An increasing forward orbit is well ordered and has precisely one starting point. -/
private theorem lampOrbit (T : X ≃o X) (a : X) (ha : a < T a) :
    ∃ s : Set X, s.IsWF ∧ (∀ z ∈ s, a ≤ z ∧ z < T z) ∧
      ∀ z, z ∈ s ↔ z = a ∨ T.symm z ∈ s := by
  let f (n : ℕ) := T^[n] a
  have hf : StrictMono f := T.strictMono.strictMono_iterate_of_lt_map ha
  have hs (n : ℕ) : f (n + 1) = T (f n) := Function.iterate_succ_apply' _ _ _
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · have hw := (Set.IsWF.of_wellFoundedLT (Set.univ : Set ℕ)).isPWO
    simpa only [Set.image_univ] using (hw.image_of_monotone hf.monotone).isWF
  · rintro _ ⟨n, rfl⟩
    exact ⟨hf.monotone (Nat.zero_le n), (hs n) ▸ hf n.lt_succ_self⟩
  · intro z
    constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        right
        exact ⟨n, by rw [hs, T.symm_apply_apply]⟩
    · rintro (rfl | ⟨n, hn⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n+1, by rw [hs, hn, T.apply_symm_apply]⟩

/-- A conjugating function supported on two increasing rays. -/
theorem lampRays [Zero X] (T : X ≃o X) (p : X) (h0 : T 0 < 0) (hp : p < T p) (x y : G) :
    ∃ h : X → G, Set.IsWF {z | h z ≠ 1} ∧ ∀ z,
      h z * ((if z = 0 then x else 1) * (if z = p then x else 1)) =
      ((if z = 0 then y else 1) * (if z = p then y else 1)) * h (T.symm z) := by
  classical
  have ha : 0 < T.symm 0 := by simpa using T.symm.strictMono h0
  obtain ⟨L, wfL, loL, stepL⟩ := lampOrbit T.symm (T.symm 0) (T.symm.strictMono ha)
  obtain ⟨R, wfR, loR, stepR⟩ := lampOrbit T p hp
  have l (z : X) : T.symm z ∈ L ↔ z = 0 ∨ z ∈ L := by
    simpa using stepL (T.symm z)
  have nL0 : (0 : X) ∉ L := fun h => (not_le.mpr ha) (loL 0 h).1
  have nR0 : (0 : X) ∉ R := fun h => h0.asymm (loR 0 h).2
  have np : T.symm p < p := by simpa using T.symm.strictMono hp
  have nLp : p ∉ L := fun h => np.asymm (loL p h).2
  have nRp : T.symm p ∉ R := fun h => (not_le.mpr np) (loR _ h).1
  have ne : (0 : X) ≠ p := by
    rintro rfl
    exact h0.asymm hp
  let h (z : X) := if z ∈ L then y⁻¹ * x else if z ∈ R then y * x⁻¹ else 1
  refine ⟨h, (wfL.union wfR).mono ?_, ?_⟩
  · intro z hz
    by_contra e
    have he : z ∉ L ∧ z ∉ R := not_or.mp e
    exact hz (by simp [h, he.1, he.2])
  · intro z
    by_cases z0 : z = 0
    · subst z
      have ml : T.symm 0 ∈ L := (l 0).mpr (Or.inl rfl)
      simp [h, ne, nL0, nR0, ml]
    by_cases zp : z = p
    · subst z
      have nlp : T.symm p ∉ L := by simp [l, ne.symm, nLp]
      have mp : p ∈ R := (stepR p).mpr (Or.inl rfl)
      simp [h, ne.symm, nlp, nRp, nLp, mp]
    have el : T.symm z ∈ L ↔ z ∈ L := by simp [l, z0]
    have er : T.symm z ∈ R ↔ z ∈ R := by simpa only [zp, false_or] using (stepR z).symm
    simp [h, el, er, z0, zp]

end K228

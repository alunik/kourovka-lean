import Mathlib

open Set Filter Topology
open scoped Classical

namespace Kourovka1349

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The translates of a sufficiently small neighborhood by a finite subgroup are disjoint. -/
private theorem separate_translates (K : Subgroup G) (hK : (K : Set G).Finite) :
    ∃ U ∈ 𝓝 (1 : G), ∀ a ∈ K, ∀ b ∈ K, ∀ y ∈ U, ∀ z ∈ U,
      a * y = b * z → a = b ∧ y = z := by
  let A := {g : G | g ∈ K ∧ g ≠ 1}
  have hA : A.Finite := hK.subset fun _ hx => hx.1
  have hV : Aᶜ ∈ 𝓝 (1 : G) := hA.isClosed.isOpen_compl.mem_nhds (by simp [A])
  have hp : {p : G × G | p.1 * p.2⁻¹ ∈ Aᶜ} ∈ 𝓝 ((1 : G), (1 : G)) := by
    have hc : Continuous (fun p : G × G => p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hV)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hp
  obtain ⟨v, hv, w, hw, hsub⟩ := hp
  refine ⟨v ∩ w, inter_mem hv hw, ?_⟩
  intro a ha b hb y hy z hz h
  have hnot : y * z⁻¹ ∉ A := hsub (show (y, z) ∈ v ×ˢ w from ⟨hy.1, hz.2⟩)
  have he : a⁻¹ * b = y * z⁻¹ := by
    rw [← mul_inv_cancel_right b z, ← h, ← mul_assoc, inv_mul_cancel_left]
  rw [← he] at hnot
  have h1 : a⁻¹ * b = 1 := by
    by_contra hne
    exact hnot ⟨K.mul_mem (K.inv_mem ha) hb, hne⟩
  have hab : a = b := inv_mul_eq_one.mp h1
  subst b
  exact ⟨rfl, mul_left_cancel h⟩

/-- Prescribe a test on the new translates and extend it by zero, invariantly under H. -/
theorem exists_patch (H K : Subgroup G) (hHK : H ≤ K) (hK : (K : Set G).Finite)
    (f : G → Bool) :
    ∃ d : G → Bool, (∀ x ∈ H, d x = false) ∧
      (∀ a ∈ H, ∀ y : G, d (a * y) = d y) ∧
      ∃ U ∈ 𝓝 (1 : G), ∀ a ∈ K, ∀ y ∈ U, d (a * y) = if a ∈ H then false else f y := by
  obtain ⟨U, hU, hsep⟩ := separate_translates K hK
  let P (x : G) := ∃ b ∈ K, b ∉ H ∧ ∃ z ∈ U, x = b * z ∧ f z = true
  let d (x : G) := if P x then true else false
  have hmul : ∀ a ∈ H, ∀ x : G, P x → P (a * x) := by
    rintro a ha _ ⟨b, hb, hbH, z, hz, rfl, hf⟩
    refine ⟨a * b, K.mul_mem (hHK ha) hb, ?_, z, hz, (mul_assoc a b z).symm, hf⟩
    intro hab
    exact hbH (by simpa using H.mul_mem (H.inv_mem ha) hab)
  have hpatch : ∀ a ∈ K, ∀ y ∈ U, d (a * y) = if a ∈ H then false else f y := by
    intro a ha y hy
    have hiff : P (a * y) ↔ a ∉ H ∧ f y = true := by
      constructor
      · rintro ⟨b, hb, hbH, z, hz, he, hf⟩
        obtain ⟨rfl, rfl⟩ := hsep a ha b hb y hy z hz he
        exact ⟨hbH, hf⟩
      · rintro ⟨haH, hf⟩
        exact ⟨a, ha, haH, y, hy, rfl, hf⟩
    by_cases haH : a ∈ H <;> cases hf : f y <;> simp [d, hiff, haH, hf]
  refine ⟨d, ?_, ?_, U, hU, hpatch⟩
  · intro x hx
    simpa [hx] using hpatch x (hHK hx) 1 (mem_of_mem_nhds hU)
  · intro a ha y
    have hiff : P (a * y) ↔ P y :=
      ⟨fun h => by simpa using hmul _ (H.inv_mem ha) _ h, hmul a ha y⟩
    simp only [d, hiff]

end Kourovka1349

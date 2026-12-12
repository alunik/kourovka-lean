import K1845.Lines
import K1845.Avoid

/-! Simultaneous choice of a shift element. -/
namespace K1845
open Subgroup Finset
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {p n : ℕ} [hp : Fact p.Prime]

theorem MaxClass.uniform (h : MaxClass G p n) {t : ℕ} (ht : t < n) (htp : t < p) :
    ∃ g : G, ∀ i, 2 ≤ i → i < t → ∀ z ∈ L G i, z ∉ L G (i+1) → ⁅g,z⁆ ∉ L G (i+2) := by
  classical
  obtain ⟨u,hu⟩ := h.lines
  obtain ⟨g,hg⟩ := avoid ((Ico 2 t).image u)
    (card_image_le.trans (by rw [Nat.card_Ico]; omega : (Ico 2 t).card ≤ p)) (by
      intro U hU
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
      rw [mem_Ico] at hi
      exact (hu i hi.1 (by omega)).card)
  exact ⟨g,fun i hi hit => (hu i hi (by omega)).shift g
    (hg _ (mem_image_of_mem u (mem_Ico.mpr ⟨hi,hit⟩)))⟩

theorem MaxClass.windows (h : MaxClass G p n) {b : ℕ} (hb : 2 ≤ b) (hn : b+p+2 < n) :
    ∃ (g : G) (q : ℕ), b ≤ q ∧ q ≤ b+1 ∧ g^p ∈ L G (p+1) ∧
      ∀ i, q ≤ i → i < q+p → ∀ z ∈ L G i, z ∉ L G (i+1) → ⁅g,z⁆ ∉ L G (i+2) := by
  classical
  have hp2 := hp.out.two_le
  obtain ⟨u,hu⟩ := h.lines
  have existQ : ∃ q, b ≤ q ∧ q ≤ b+1 ∧ u q = u 2 := by
    rcases h.adjacent u hu b hb (by omega) with e|e
    · exact ⟨b, le_rfl, by omega, e⟩
    · exact ⟨b+1, by omega, le_rfl, e⟩
  obtain ⟨q,hbq,hqb,hq⟩ := existQ
  have card := two_lists u q p (by omega) hp2 hq (fun i hi hi' => h.adjacent u hu i hi (by omega))
  obtain ⟨g,hg⟩ := avoid _ card (by
    intro U hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    simp only [mem_union, mem_Icc, mem_Ico] at hi
    exact (hu i (by omega) (by omega)).card)
  refine ⟨g,q,hbq,hqb,?_,?_⟩
  · have aux : ∀ i, 2 ≤ i → i ≤ p+1 → g^p ∈ L G i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => h.pow_mem g
      | succ i hi ih =>
        intro hi'
        have hn' := hg _ (mem_image_of_mem u
          (mem_union_left (Ico q (q+p)) (mem_Icc.mpr ⟨hi, by omega⟩ : i ∈ Icc 2 p)))
        by_contra hh
        apply (hu i hi (by omega)).shift g hn' (g^p) (ih (by omega)) hh
        rw [commutatorElement_eq_one_iff_commute.mpr ((Commute.refl g).pow_right p)]
        exact one_mem _
    exact aux _ (by omega) le_rfl
  · intro i hi hi'
    exact (hu i (by omega) (by omega)).shift g (hg _ (mem_image_of_mem u
      (mem_union_right (Icc 2 p) (mem_Ico.mpr ⟨hi, hi'⟩))))

end K1845

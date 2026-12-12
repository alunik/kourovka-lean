import Mathlib
import Kourovka1489.PowerGroup
import Kourovka1490.SpectralExtractOrder

/-!
# The group commutator order as a source of spectral data

The lower central series starts with the entire group at index zero. The
ordinary commutator inclusion thus gives an initial excess order of one.
-/

namespace Kourovka1490.Spectral
open Kourovka1489

variable {G : Type*} [Group G] {b R M p k : ℕ}

theorem group_extraction
    (hdiag : ∀ i, b ≤ i → 2*i+R+8 ≤ M →
      ¬ ⁅gamma G i,gamma G i⁆ ≤ gamma G (2*i+R+6))
    (supply : ∀ B D m, b ≤ B → m ≤ M →
      (∀ i j, B ≤ i → B ≤ j → i+j+D ≤ m →
        ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+D)) →
      ∃ c : ℕ → ℕ → ZMod p, RelationLaws B D k m
        (fun i j d => ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+d)) c) :
    ∃ f : ℕ → ℕ → ℕ, Extraction b R M p k f := by
  have hγ : Antitone (gamma G) := Subgroup.lowerCentralSeries_antitone _
  refine extraction_of_relation
    (H := fun i j d => ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+d)) ?_ ?_ ?_ ?_
  · intro i j d d' hdd' h
    exact le_trans h (hγ (by omega : i+j+d ≤ i+j+d'))
  · intro i j _ _
    exact Kourovka1489.Power.gamma_comm G i j
  · intro i hi hm h
    exact hdiag i hi hm (le_trans h (hγ (by omega : 2*i+R+6 ≤ i+i+(R+7))))
  · intro B D m hb _ _ hm ho
    exact supply B D m hb hm ho

end Kourovka1490.Spectral

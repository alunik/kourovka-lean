import Kourovka859.Common

open Set Topology
open scoped Pointwise commutatorElement
namespace Protasov

variable {G : Type*} [Group G]

def eng : ℕ → G → G → G
  | 0, x, _ => x
  | n+1, x, y => ⁅eng n x y, y⁆

theorem eng_map {H : Type*} [Group H] (φ : G →* H) (n : ℕ) (x y : G) :
    φ (eng n x y) = eng n (φ x) (φ y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eng, map_commutatorElement, ih, eng]

theorem eng_in_lower {V : Subgroup G} {x y : G} (hx : x ∈ V) (hy : y ∈ V)
    (n : ℕ) : eng n x y ∈ V.lowerCentralSeries n := by
  induction n with
  | zero => exact hx
  | succ n ih => exact Subgroup.commutator_mem_commutator ih hy

theorem eng_vanish (ln : LocalNil G) (x y : G) : ∃ m : ℕ, eng (m+1) x y = 1 := by
  let H := Subgroup.closure ({x,y} : Set G)
  have fg : H.FG := (Subgroup.fg_iff H).mpr ⟨{x,y}, rfl, by simp⟩
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp (ln H fg)
  have hx : x ∈ H := Subgroup.subset_closure (by simp)
  have hy : y ∈ H := Subgroup.subset_closure (by simp)
  have he := eng_in_lower hx hy n
  rw [hn, Subgroup.mem_bot] at he
  exact ⟨n, by rw [eng, he, commutatorElement_one_left]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem eng_cont (n : ℕ) :
    Continuous (fun z : G × G => eng n z.1 z.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    simp only [eng, commutatorElement_def]
    exact ((ih.mul continuous_snd).mul ih.inv).mul continuous_snd.inv

theorem finite_good_bound {ι : Type*} (s : Finset ι) (f : ι → Subgroup G)
    (hf : ∀ i, Good (f i)) : ∃ K : Subgroup G, Good K ∧ ∀ i ∈ s, f i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ⟨inferInstance, ?_⟩, by simp⟩
    simpa only [Subgroup.coe_bot] using (isCompact_singleton (x := (1 : G)))
  | @insert a s _ ih =>
    obtain ⟨K, hK, hsub⟩ := ih
    refine ⟨f a ⊔ K, (hf a).sup hK, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact le_sup_left
    · exact le_trans (hsub i hi) le_sup_right

variable [T2Space G] [LocallyCompactSpace G]

theorem eng_open (ln : LocalNil G) :
    ∃ n : ℕ, 0 < n ∧ ∃ O : Set (G × G), IsOpen O ∧ O.Nonempty ∧
      ∀ p ∈ O, eng n p.1 p.2 = 1 := by
  let F (i : ℕ) : Set (G × G) := {p | eng (i+1) p.1 p.2 = 1}
  have hc : ∀ i, IsClosed (F i) := fun i => isClosed_eq (eng_cont (i+1)) continuous_const
  have cov : (⋃ i, F i) = univ := by
    apply eq_univ_of_forall
    exact fun p => mem_iUnion.mpr (eng_vanish ln p.1 p.2)
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc cov
  exact ⟨i+1, Nat.succ_pos _, interior (F i), isOpen_interior, hi,
    fun _ hp => interior_subset hp⟩

end Protasov

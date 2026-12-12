import Kourovka1751.Illanes

open Set
noncomputable section
namespace K1751
universe u

open Illanes

/-- Minimize the number of colors separately inside each open patch.
The selected colors become dense there, and disjoint patches glue. -/
private theorem many_of_not_bound {X : Type u} [TopologicalSpace X]
    (n : ℕ) (h : ¬ Bound X n) : Many (Fin n) (univ : Set X) univ := by
  classical
  unfold Bound at h
  push Not at h
  obtain ⟨α, hf, c, hc⟩ := h
  let _ : Finite α := hf
  apply many_glue
  intro V hV
  have hp : ∃ m : ℕ, ∃ W, Part W V ∧ (c '' W).ncard = m :=
    ⟨_, V, hV.self, rfl⟩
  obtain ⟨W, hW, he⟩ := Nat.find_spec hp
  have same (O : Set X) (hO : Part O W) : c '' O = c '' W := by
    have hle : Nat.find hp ≤ (c '' O).ncard :=
      Nat.find_min' hp ⟨O, hO.trans hW, rfl⟩
    exact Set.eq_of_subset_of_ncard_le (image_mono hO.2.2) (he.le.trans hle) (Set.toFinite _)
  obtain ⟨x, hx, hinj⟩ := hc W hW.1 hW.2.1
  refine ⟨W, hW, fun i : Fin n => {y | c y = c (x i.castSucc)}, ?_, ?_⟩
  · intro i
    refine ⟨subset_univ _, ?_⟩
    intro O hO
    have hm : c (x i.castSucc) ∈ c '' O := by
      rw [same O hO]
      exact ⟨x i.castSucc, hx _, rfl⟩
    exact hm
  · intro i j y hi hj
    change c y = c (x i.castSucc) at hi
    change c y = c (x j.castSucc) at hj
    exact Fin.castSucc_injective n (hinj (hi.symm.trans hj))

theorem exists_bound {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (hr : ¬ OmegaRes G) : ∃ k : ℕ, Bound G k := by
  by_contra hn
  exact hr (omega_of_finite fun n => many_of_not_bound n (fun hb => hn ⟨n, hb⟩))

/-- Pull the witness patch back from a left coset meeting it. Openness
of the subgroup and continuity of the choice of representatives are unnecessary. -/
theorem bound_subgroup {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {k : ℕ} (hb : Bound G k) (H : Subgroup G) : Bound H k := by
  classical
  intro α hf c
  let proj (g : G) : H :=
    ⟨(QuotientGroup.mk g : G ⧸ H).out⁻¹ * g,
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g : G ⧸ H))⟩
  obtain ⟨U, ho, ⟨x, hx⟩, hu⟩ := hb (c ∘ proj)
  let r : G := (QuotientGroup.mk x : G ⧸ H).out
  let t : H → G := fun y => r * y.val
  have ht : Continuous t := continuous_const.mul continuous_subtype_val
  have he : t (proj x) = x := mul_inv_cancel_left r x
  have key (y : H) : proj (t y) = y := by
    apply Subtype.ext
    change (QuotientGroup.mk (r * y.val) : G ⧸ H).out⁻¹ * (r * y.val) = y.val
    have hr : (QuotientGroup.mk r : G ⧸ H) = QuotientGroup.mk x :=
      QuotientGroup.out_eq' (QuotientGroup.mk x : G ⧸ H)
    rw [QuotientGroup.mk_mul_of_mem r y.property, hr]
    exact inv_mul_cancel_left r y.val
  refine ⟨t ⁻¹' U, ho.preimage ht, ⟨proj x, ?_⟩, ?_⟩
  · exact show t (proj x) ∈ U from he.symm ▸ hx
  · intro y hy hinj
    apply hu (t ∘ y) hy
    intro i j hij
    apply hinj
    change c (proj (t (y i))) = c (proj (t (y j))) at hij
    rw [key, key] at hij
    exact hij

end K1751

import Roman.Defs

/-! Passing the normalizer of a conjugacy orbit to a quotient. -/

namespace Roman

variable {G : Type*} [Group G]

theorem normalizer_lift (S N : Subgroup G) [N.Normal] (t : G)
    (h : t ∈ Subgroup.normalizer ((S ⊔ N : Subgroup G) : Set G)) :
    QuotientGroup.mk' N t ∈
      Subgroup.normalizer ((S.map (QuotientGroup.mk' N)) : Set (G ⧸ N)) := by
  rw [← Subgroup.mem_comap,
    Subgroup.comap_normalizer_eq_of_surjective _ (QuotientGroup.mk'_surjective N),
    Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  exact h

theorem commute_orbit (o : OrbitLaw G) (S : Subgroup G) [IsMulCommutative S]
    (a t : G) (ha : a ∈ S) (ht : t ∈ Subgroup.normalizer (S : Set G)) :
    ∃ n : ℕ, 0 < n ∧ Commute (t^n) a := by
  have hm (i : ℤ) : t^i * a * (t^i)⁻¹ ∈ S :=
    (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (S : Set G)).zpow_mem ht i) a).mp ha
  exact o a t fun i j => (Subgroup.le_centralizer S (hm j)) _ (hm i)

theorem orbit_normalizer (a t : G) :
    t ∈ Subgroup.normalizer
      ((Subgroup.closure (Set.range fun i : ℤ => t^i * a * (t^i)⁻¹)) : Set G) := by
  let f (i : ℤ) := t^i * a * (t^i)⁻¹
  have shift (i : ℤ) : MulAut.conj t (f i) = f (1+i) := by
    simp only [f, MulAut.conj_apply, zpow_add, zpow_one, mul_inv_rev, mul_assoc]
  apply Subgroup.normalizer_le_normalizer_closure (Set.range f)
  rw [Subgroup.mem_normalizer_iff_conj_image_eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨1+i, (shift i).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨f (i-1), ⟨i-1, rfl⟩, by rw [shift, show 1 + (i-1) = i by omega]⟩

end Roman

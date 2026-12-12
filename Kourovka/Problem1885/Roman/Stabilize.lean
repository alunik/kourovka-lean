import Roman.Noeth

/-! Lifting a normalizer condition through a finite part of the radical. -/

namespace Roman

open Subgroup

variable {G : Type*} [Group G]

/-- If a finitely generated group H normalizes S modulo the radical and S is finitely
generated, a single normal Noetherian subgroup suffices in place of the radical. -/
theorem stabilize (S H : Subgroup G) (hs : S.FG) (hh : H.FG)
    (he : H ≤ Subgroup.normalizer ((S ⊔ radical G : Subgroup G) : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ Noeth N ∧
      H ≤ Subgroup.normalizer ((S ⊔ N : Subgroup G) : Set G) := by
  obtain ⟨s, es, fs⟩ := S.fg_iff.mp hs
  obtain ⟨t, et, ft⟩ := H.fg_iff.mp hh
  have hsS : s ⊆ S := (closure_le S).mp es.le
  have htH : t ⊆ H := (closure_le H).mp et.le
  let T := t ∪ (fun x : G => x⁻¹) '' t
  have fT : T.Finite := ft.union (ft.image _)
  have hTH : T ⊆ H := by
    rintro _ (ht | ⟨g, hg, rfl⟩)
    · exact htH ht
    · exact H.inv_mem (htH hg)
  -- Record the conjugates for both directions of each generator of H.
  let R := ⋃ g ∈ T, (fun x : G => g * x * g⁻¹) '' s
  have fR : R.Finite := fT.biUnion fun _ _ => fs.image _
  have hR : R ⊆ (S ⊔ radical G : Subgroup G) := by
    intro y hy
    obtain ⟨g, hg, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hy
    exact (he (hTH hg) x).mp ((show S ≤ S ⊔ radical G from le_sup_left) (hsS hx))
  have herr : ∀ y : R, ∃ e ∈ radical G, (y : G) * e⁻¹ ∈ S := by
    intro y
    obtain ⟨x, hx, e, he', hxe⟩ := mem_sup_of_normal_right.mp (hR y.2)
    exact ⟨e, he', by rwa [← hxe, mul_inv_cancel_right]⟩
  choose e heK heS using herr
  have : Finite R := fR.to_subtype
  have heR : Set.range e ⊆ radical G := by
    rintro _ ⟨y, rfl⟩
    exact heK y
  obtain ⟨N, hn, hN, hcover⟩ := cover_finite (Set.finite_range e) heR
  have hRN : R ⊆ (S ⊔ N : Subgroup G) := by
    intro y hy
    let z : R := ⟨y, hy⟩
    exact mem_sup_of_normal_right.mpr
      ⟨_, heS z, e z, hcover ⟨z, rfl⟩, inv_mul_cancel_right y (e z)⟩
  -- The inclusion on generators extends to S and normality handles N.
  have hconj : ∀ g ∈ T, ∀ x ∈ S ⊔ N, g * x * g⁻¹ ∈ S ⊔ N := by
    intro g hg
    let U := (S ⊔ N).comap (MulAut.conj g).toMonoidHom
    have hSU : S ≤ U := by
      rw [← es]
      apply (closure_le U).mpr
      exact fun x hx => hRN (Set.mem_iUnion₂.mpr ⟨g, hg, x, hx, rfl⟩)
    have hNU : N ≤ U := fun x hx =>
      (show N ≤ S ⊔ N from le_sup_right) (hn.conj_mem x hx g)
    exact fun x hx => (show S ⊔ N ≤ U from sup_le hSU hNU) hx
  refine ⟨N, hn, hN, ?_⟩
  rw [← et]
  apply (closure_le _).mpr
  intro g hg x
  refine ⟨hconj g (Or.inl hg) x, ?_⟩
  intro hx
  change x ∈ S ⊔ N
  simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    hconj g⁻¹ (Or.inr ⟨g, hg, rfl⟩) (g * x * g⁻¹) hx

end Roman

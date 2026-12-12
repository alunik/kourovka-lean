import Mathlib

namespace K1798
universe u
open scoped commutatorElement
variable {G : Type u} [Group G]

/-- Right cosets covered by B remain covered under the monoid generators. -/
theorem cosetCover (H : Subgroup G) (B X : Finset G)
    (hx : Submonoid.closure (X : Set G) = ⊤)
    (h1 : ∃ c ∈ B, (1 : G) * c⁻¹ ∈ H)
    (hs : ∀ b ∈ B, ∀ x ∈ X, ∃ c ∈ B, b * x * c⁻¹ ∈ H) : H.FiniteIndex := by
  let D : Submonoid G := {
    carrier := {g | ∀ b ∈ B, ∃ c ∈ B, b * g * c⁻¹ ∈ H}
    one_mem' := by
      intro b hb
      exact ⟨b, hb, by simp⟩
    mul_mem' := by
      intro g h hg hh b hb
      obtain ⟨c, hc, hbc⟩ := hg b hb
      obtain ⟨d, hd, hcd⟩ := hh c hc
      exact ⟨d, hd, by simpa [mul_assoc] using H.mul_mem hbc hcd⟩ }
  have htop : ⊤ ≤ D := by
    rw [← hx, Submonoid.closure_le]
    exact fun x h b hb => hs b hb x h
  let F : ↥B → G ⧸ H := fun b => QuotientGroup.mk (b.val⁻¹)
  have hf : Function.Surjective F := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb, hb'⟩ := h1
    have hd : x⁻¹ ∈ D := htop (Submonoid.mem_top _)
    obtain ⟨c, hc, hc'⟩ := hd b hb
    refine ⟨⟨c, hc⟩, ?_⟩
    change QuotientGroup.mk (s := H) (c⁻¹) = QuotientGroup.mk x
    apply QuotientGroup.eq.mpr
    simpa [mul_assoc] using H.inv_mem (H.mul_mem hb' hc')
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective F hf)

theorem commCover (N L : Subgroup G) [N.Normal] :
    ∃ H : Subgroup G, ∀ h, h ∈ H ↔ ∀ y ∈ L, ⁅y, h⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  refine ⟨(Subgroup.centralizer (L.map q : Set (G ⧸ N))).comap q, ?_⟩
  intro h
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff_commutator_eq_one]
  have mem (g : G) : q g = 1 ↔ g ∈ N := by
    change g ∈ (QuotientGroup.mk' N).ker ↔ _
    rw [QuotientGroup.ker_mk']
  constructor
  · intro H y hy
    rw [← mem, map_commutatorElement]
    exact H _ (Subgroup.mem_map_of_mem q hy)
  · intro H z hz
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hz
    rw [← map_commutatorElement, mem]
    exact H y hy

theorem polynomialGroup (G : Type u) [Group G] [Group.FG G] :
    ∃ P : Subgroup (G → G), Group.FG P ∧ (∀ g : G, (fun _ : G => g) ∈ P) ∧
      (fun x : G => x) ∈ P := by
  classical
  obtain ⟨X, hx, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let c : G →* (G → G) := {
    toFun := fun a _ => a
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let U := insert (fun x : G => x) (c '' X)
  let P := Subgroup.closure U
  have : Finite U := ((hfin.image c).insert _).to_subtype
  refine ⟨P, inferInstance, ?_, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  have hc : ⊤ ≤ P.comap c := by
    rw [← hx, Subgroup.closure_le]
    exact fun x h => Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem c h))
  exact fun g => hc (Subgroup.mem_top g)
end K1798

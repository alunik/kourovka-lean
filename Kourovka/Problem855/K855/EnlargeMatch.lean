import K855.Base

noncomputable section
namespace K855.Enlarge
open scoped Classical
universe u
variable {U : Type u} [Group U] [Group.FG U] [Infinite U]

/-- Move all points by finitely many possible left translations, injectively
and missing the identity. This gives all the auxiliary slices needed below. -/
theorem shift_exists (U : Type u) [Group U] [Group.FG U] [Infinite U] :
    ∃ (L : Finset U) (φ c : U → U), Function.Injective φ ∧
      (∀ u, φ u ≠ 1) ∧ (∀ u, c u ∈ L) ∧ ∀ u, φ u = c u * u := by
  obtain ⟨S, hgen, hfin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp ‹Group.FG U›)
  let L : Finset U := insert 1 hfin.toFinset
  let t (x : U) : Finset U := (L.image (fun g => g * x)).erase 1
  have hhall : ∀ F : Finset U, F.card ≤ (F.biUnion t).card := by
    intro F
    by_cases hF : F.Nonempty
    · let W := insert (1 : U) (F.biUnion t)
      have hreach : ∀ g ∈ L, ∀ x ∈ F, g * x ∈ W := by
        intro g hg x hx
        by_cases h : g * x = 1
        · simp [W, h]
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨x, hx, Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩⟩)
      have hFW : F ⊆ W := by
        intro x hx
        simpa using hreach 1 (by simp [L]) x hx
      have hstrict : F ⊂ W := by
        refine ⟨hFW, ?_⟩
        intro hWF
        let H : Submonoid U := {
          carrier := {g | ∀ x ∈ F, g * x ∈ F}
          one_mem' := by intro x hx; simpa using hx
          mul_mem' := by
            intro g h hg hh x hx
            rw [mul_assoc]
            exact hg _ (hh x hx) }
        have hSH : S ⊆ H := by
          intro g hg x hx
          exact hWF (hreach g (by simp [L, hg]) x hx)
        have htop : (⊤ : Submonoid U) ≤ H := by
          rw [← hgen]
          exact Submonoid.closure_le.mpr hSH
        obtain ⟨x, hx⟩ := hF
        obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset F
        have h : y * x⁻¹ ∈ H := htop (Submonoid.mem_top _)
        exact hy (by simpa using h x hx)
      have hlt := Finset.card_lt_card hstrict
      have hle : W.card ≤ (F.biUnion t).card + 1 := Finset.card_insert_le _ _
      exact Nat.le_of_lt_succ (hlt.trans_le hle)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]
  obtain ⟨φ, hφ, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hm (u : U) : ∃ g ∈ L, g * u = φ u :=
    Finset.mem_image.mp (Finset.mem_erase.mp (hmem u)).2
  choose c hc hcu using hm
  exact ⟨L, φ, c, hφ, fun u => (Finset.mem_erase.mp (hmem u)).1, hc, fun u => (hcu u).symm⟩

end K855.Enlarge

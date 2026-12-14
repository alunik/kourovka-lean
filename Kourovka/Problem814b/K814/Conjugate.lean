import K814.Affine
import K814.Action

namespace K814

/-- Conjugation by an invertible triangular change of coordinates preserves
the first coordinate moved by each nonidentity element. -/
theorem Ranked.conj {G : Type} [Group G] {w : G → ℕ} {n : ℕ}
    {ρ : G →* Equiv.Perm Vec} (hr : Ranked w n ρ)
    {e : Equiv.Perm Vec} (h : Aff e n) (hi : Aff (⇑e⁻¹) n) :
    ∃ σ : G →* Equiv.Perm Vec, Ranked w n σ ∧ ∀ x z, σ x z = e⁻¹ (ρ x (e z)) := by
  let σ := (MulAut.conj e⁻¹).toMonoidHom.comp ρ
  have eq (x : G) : σ x = e⁻¹ * ρ x * e := by
    change MulAut.conj e⁻¹ (ρ x) = _
    rw [MulAut.conj_apply, inv_inv]
  have app (x : G) (z : Vec) : σ x z = e⁻¹ (ρ x (e z)) := by
    rw [eq]
    rfl
  have above (x : G) (j : ℕ) (hj : w x < j) (z : Vec) : σ x z j = z j := by
    rw [app]
    have same := hi.eqOn (x := ρ x (e z)) (y := e z) (i := j)
      (fun k hk => hr.2.1 x k (hj.trans_le hk) (e z))
    exact same.trans (congrFun (e.symm_apply_apply z) j)
  refine ⟨σ, ⟨?_, above, ?_⟩, app⟩
  · intro x
    rw [eq]
    exact conjugate_tri h hi (hr.1 x)
  · intro x hx fixed
    apply hr.2.2 x hx
    intro z
    obtain ⟨y,rfl⟩ := e.surjective z
    have same : ∀ j, w x ≤ j → σ x y j = y j := by
      intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · exact fixed y
      · exact above x j hlt y
    have he := h.eqOn same
    rw [app] at he
    exact (congrFun (e.apply_symm_apply (ρ x (e y))) (w x)).symm.trans he

end K814

import IAG.ApCorrection
import IAG.Core
import IAG.Small

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup (of)
universe u
variable {X : Type u}

namespace Approximation

/-- The two copies of the prescribed letters may be related by any permutation
that fixes the remaining letters of Y. No condition on the other letters is needed. -/
theorem correct {D Y : Set X} (hD : D ⊆ Y) (r : Equiv.Perm X)
    (hr : ∀ x ∈ Y \ D, r x = x) (hdis : Disjoint (r '' D) Y)
    (v : Aut X) (hs : Supp v Y)
    (hv : ∀ x ∈ D, Abelianization.of (v (of x)) = Abelianization.of (of x)) :
    ∃ b : Aut X, IA b ∧ Supp b (Y ∪ r '' D) ∧ Ag b v D := by
  classical
  let S := Y ∪ r '' D
  let T := D ∪ r '' D
  have hT : T ⊆ S := Set.union_subset_union_left _ hD
  have hsub : r '' Y ⊆ (Y \ D) ∪ r '' D := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hd : x ∈ D
    · exact Or.inr ⟨x, hd, rfl⟩
    · rw [hr x ⟨hx, hd⟩]
      exact Or.inl ⟨hx, hd⟩
  have hsubS : r '' Y ⊆ S := by
    intro x hx
    exact (hsub hx).elim (fun h => Or.inl h.1) Or.inr
  have hdisD : ∀ x ∈ D, x ∉ r '' Y := by
    intro x hx hx'
    rcases hsub hx' with h|h
    · exact h.2 hx
    · exact Set.disjoint_left.mp hdis h (hD hx)
  have hdisT : ∀ x ∈ T, x ∉ Y \ D := by
    rintro x (hx|hx) h
    · exact h.2 hx
    · exact Set.disjoint_left.mp hdis hx h.1
  have hv' : ∀ x ∈ D, v (of (r x)) = of (r x) := by
    intro x hx
    exact hs.2 _ (Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩)
  let q := ren r * v⁻¹ * (ren r)⁻¹
  let w := v * q
  have hq : Supp q (r '' Y) := hs.inv.renamed r
  have hw : Supp w S := (hs.mono Set.subset_union_left).mul (hq.mono hsubS)
  have hwD : Ag w v D := by
    intro x hx
    change v (q (of x)) = v (of x)
    rw [hq.2 x (hdisD x hx)]
  have hwT : ∀ x ∈ T, Abelianization.of (w (of x)) = Abelianization.of (of x) := by
    rintro x (hx|⟨y, hy, rfl⟩)
    · rw [hwD x hx]
      exact hv x hx
    · change Abelianization.of (v (ren r (v⁻¹ ((ren r)⁻¹ (of (r y)))))) = _
      rw [ren_inv_of, Equiv.symm_apply_apply]
      have he := ab_apply (v * ren r) (ab_inv v (of y) (hv y hy))
      rw [MulAut.mul_apply, MulAut.mul_apply, ren_of, hv' y hy] at he
      exact he
  obtain ⟨f, hf, hcomp⟩ := discrepancy r v hr hv hv'
  let c : X → FreeGroup X := fun x => if x ∈ Y \ D then f (v⁻¹ (of x)) else 1
  have hcz : ∀ x ∉ Y \ D, c x = 1 := fun _ hx => ite_eq_right hx
  have hc : ∀ x, c x ∈ span T := by
    intro x
    by_cases hx : x ∈ Y \ D
    · simp only [c, ite_eq_left hx]
      exact hf _
    · rw [hcz x hx]
      exact (span T).one_mem
  obtain ⟨e, he, hce⟩ := triangular hT c hc
    (fun x hx => hcz x (hdisT x hx))
    (fun x hx => hcz x (fun h => hx (Or.inl h.1)))
  have hwZ : ∀ x ∈ Y \ D, w (of x) = v (ren r (v⁻¹ (of x))) := by
    intro x hx
    have hi : r.symm x = x := r.symm_apply_eq.mpr (hr x hx).symm
    change v (ren r (v⁻¹ ((ren r)⁻¹ (of x)))) = _
    rw [ren_inv_of, hi]
  refine ⟨w * e, ia_of ?_, hw.mul he, ?_⟩
  · intro x
    rw [MulAut.mul_apply, hce, map_mul, map_mul, ab_span w hwT (hc x)]
    by_cases hx : x ∈ Y \ D
    · rw [hwZ x hx]
      have h := hcomp (v⁻¹ (of x)) (hs.1 x hx.1).2
      rw [MulAut.apply_inv_self] at h
      simp only [c, ite_eq_left hx]
      exact h
    · rw [hcz x hx, map_one, mul_one]
      by_cases h : x ∈ T
      · exact hwT x h
      · have hout : x ∉ S := by
          rintro (hY|hrD)
          · exact hx ⟨hY, fun hd => h (Or.inl hd)⟩
          · exact h (Or.inr hrD)
        rw [hw.2 x hout]
  · intro x hx
    rw [MulAut.mul_apply, hce, hcz x (hdisT x (Or.inl hx)), mul_one, hwD x hx]

end Approximation

/-- Correct a finite free basis completion while preserving a small set pointwise. -/
theorem approx_of_complete [Infinite X]
    (completion : ∀ (u0 : Aut X) (D Y : Set X), Y.Finite → D ⊆ Y →
      (∀ x ∈ D, u0 (of x) ∈ span Y) → ∃ v : Aut X, Supp v Y ∧ Ag v u0 D)
    (a : Aut X) (ha : IA a) (A D : Set X) (hA : Small A) (hf : D.Finite)
    (hfix : ∀ x ∈ A, a (of x) = of x) :
    ∃ b : Aut X, IA b ∧ (∃ Y : Set X, Y.Finite ∧ Supp b Y) ∧ Ag b a D ∧
      (∀ x ∈ A, b (of x) = of x) := by
  obtain ⟨U, hu, hvals⟩ := finite_values a hf
  let Y := D ∪ U
  have hy : Y.Finite := hf.union hu
  let K := D ∪ (Y ∩ A)
  have hk : K ⊆ Y := by
    rintro x (hd|h)
    · exact Or.inl hd
    · exact h.1
  have hi : ∀ x ∈ K, a (of x) ∈ span Y := by
    rintro x (hd|h)
    · exact mono Set.subset_union_right (hvals x hd)
    · rw [hfix x h.2]
      exact gen h.1
  obtain ⟨v, hs, hag⟩ := completion a K Y hy hk hi
  have hd : Disjoint (Y \ K) K := Set.disjoint_left.mpr fun _ hx => hx.2
  obtain ⟨r, hr, hdis⟩ := fresh (Y \ K) K (Y ∪ A) (hy.sdiff) (hy.subset hk)
    hd ((small_fin hy).union hA)
  have hv : ∀ x ∈ K, Abelianization.of (v (of x)) = Abelianization.of (of x) := by
    intro x hx
    rw [hag x hx]
    exact ha _
  obtain ⟨b, hb, hsup, hbv⟩ := Approximation.correct hk r hr
    (hdis.mono_right Set.subset_union_left) v hs hv
  have hba : Ag b a K := fun x hx => (hbv x hx).trans (hag x hx)
  refine ⟨b, hb, ⟨_, hy.union ((hy.subset hk).image r), hsup⟩, ?_, ?_⟩
  · exact fun x hx => hba x (Or.inl hx)
  · intro x hx
    by_cases h : x ∈ Y
    · exact (hba x (Or.inr ⟨h, hx⟩)).trans (hfix x hx)
    · apply hsup.2
      rintro (hy'|hr')
      · exact h hy'
      · exact Set.disjoint_left.mp hdis hr' (Or.inr hx)

end IAG

import Kourovka1324.PeelFamily

open Filter Topology Set
noncomputable section
namespace K1324.Peel
universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Impose the local requirements on both centers and in both directions. -/
theorem Family.pair [IsTopologicalGroup G] [T2Space G]
    (cov : Covered (Set.univ : Set G)) (central : Central G)
    {C : Set G} (hC : ∀ t ∈ C, t⁻¹ ∈ C) (A : Family C)
    (P : G → G → Prop) (hp : ∀ t ∈ C, ∀ᶠ v in 𝓝 (1 : G), P t v) :
    ∃ D : Family C, D.union ⊆ A.union ∧
      (∀ t ∈ C, ∀ x ∈ D.V t, x⁻¹ ∈ D.V t⁻¹) ∧
      ∀ t ∈ C, ∀ x ∈ D.V t, Commute t (t⁻¹*x) ∧ P t (t⁻¹*x) := by
  have ex (t : G) (ht : t ∈ C) :
      ∃ W, IsClopen W ∧ 1 ∈ W ∧ W ⊆ {v : G | t*v ∈ A.V t ∧ Commute t v ∧ P t v} := by
    apply peelClopen cov
    have h : Continuous fun v : G => t*v := continuous_const.mul continuous_id
    have H : ∀ᶠ v in 𝓝 (1 : G), t*v ∈ A.V t :=
      h.continuousAt.preimage_mem_nhds (t := A.V t)
        (by simpa only [mul_one] using (A.clopen t ht).isOpen.mem_nhds (A.self t ht))
    exact H.and ((central t).and (hp t ht))
  choose! W hc hs hw using ex
  let E (t : G) := (W t ∩ W t⁻¹) ∩ Inv.inv ⁻¹' (W t ∩ W t⁻¹)
  let V (t : G) := (fun x : G => t⁻¹*x) ⁻¹' E t
  have hcl : ∀ t ∈ C, IsClopen (V t) := by
    intro t ht
    have h := (hc t ht).inter (hc _ (hC t ht))
    exact (h.inter (h.preimage continuous_inv)).preimage (continuous_const.mul continuous_id)
  have hself : ∀ t ∈ C, t ∈ V t := by
    intro t ht
    simp [V,E,hs t ht,hs _ (hC t ht)]
  have spec (t : G) (ht : t ∈ C) (x : G) (hx : x ∈ V t) :
      x ∈ A.V t ∧ Commute t (t⁻¹*x) ∧ P t (t⁻¹*x) := by
    have h := hw t ht (show t⁻¹*x ∈ W t from hx.1.1)
    exact ⟨by simpa only [mul_inv_cancel_left] using h.1,h.2⟩
  let D := A.shrink V hcl hself (fun t ht x hx => (spec t ht x hx).1)
  refine ⟨D,?_,?_,fun t ht x hx => (spec t ht x hx).2⟩
  · rintro x ⟨t,ht,hx⟩
    exact ⟨t,ht,(spec t ht x hx).1⟩
  · intro t ht x hx
    have hc' : Commute t x⁻¹ := by
      apply Commute.inv_right
      simpa only [mul_inv_cancel_left] using
        (Commute.refl t).mul_right (spec t ht x hx).2.1
    have he : (t⁻¹)⁻¹ * x⁻¹ = (t⁻¹*x)⁻¹ := by rw [mul_inv_rev, inv_inv, hc'.eq]
    change t⁻¹*x ∈ E t at hx
    change (t⁻¹)⁻¹ * x⁻¹ ∈ E t⁻¹
    rw [he]
    simp only [E,mem_inter_iff,mem_preimage,inv_inv] at hx ⊢
    exact ⟨hx.2.symm,hx.1.symm⟩

variable {I : Type u} [LinearOrder I] [OrderBot I] {B : Subgroup G}

def Long (R : Ranks G I B) (F : G → ℕ) (n : ℕ) (t v : G) : Prop :=
  v ∉ B → ∀ h, R.r h ≤ R.r t → n < F (v*h)

/-- A single simultaneous step on one layer of scheduled inputs. The gate U
consists of the points at which all preceding steps did nothing. -/
structure Stage (R : Ranks G I B) (F : G → ℕ) (n : ℕ) (U S : Set G) where
  d : G → G
  one : d 1 = 1
  inv : ∀ x, d x⁻¹ = (d x)⁻¹
  comm : ∀ x, Commute (d x) ((d x)⁻¹*x)
  near : ∀ x, ∀ᶠ y in 𝓝 (1 : G), d (x*y) = d x
  hit : ∀ t ∈ S, d t = t
  grow : ∀ x, d x ≠ 1 → Long R F n (d x) ((d x)⁻¹*x)
  reset : ∀ x ∈ U, (d x)⁻¹*x ∈ U ∧ d ((d x)⁻¹*x) = 1

theorem makeStage [IsTopologicalGroup G] [T2Space G] (R : Ranks G I B) (F : G → ℕ)
    (cov : Covered (Set.univ : Set G)) (hc : Central G)
    (gr : ∀ t n, ∀ᶠ v in 𝓝 (1 : G), Long R F n t v)
    (n : ℕ) (U S : Set G) (hu : U ∈ 𝓝 1) (hs : Expanded S) :
    Nonempty (Stage R F n U S) := by
  let C := (S ∪ Inv.inv ⁻¹' S) \ {1}
  have hC : ∀ t ∈ C, t⁻¹ ∈ C := by
    intro t ht
    simp only [C,Set.mem_sdiff,mem_union,mem_preimage,mem_singleton_iff,inv_inv,
      inv_eq_one] at ht ⊢
    exact ⟨ht.1.symm,ht.2⟩
  obtain ⟨A,ha⟩ := Family.away cov (peelMerge hs) (show C ⊆ _ from sdiff_subset)
    (fun h => h.2 rfl)
  let P := fun t v => v ∈ U ∧ v ∉ A.union ∧ Long R F n t v
  have hp (t : G) (_ : t ∈ C) : ∀ᶠ v in 𝓝 (1 : G), P t v :=
    (eventually_mem_set.mpr hu).and
      ((eventually_mem_set.mpr (A.closed.isOpen_compl.mem_nhds ha)).and (gr t n))
  obtain ⟨D,hd,hi,hp'⟩ := A.pair cov hc hC P hp
  have hone := D.outside (fun h => ha (hd h))
  refine ⟨⟨D.center,hone,D.inverse hC hi,?_,D.near,?_,?_,?_⟩⟩
  · intro x
    by_cases hx : x ∈ D.union
    · obtain ⟨t,ht,hx⟩ := hx
      rw [D.inside ht hx]
      exact (hp' t ht x hx).1
    · rw [D.outside hx]
      exact Commute.one_left _
  · intro t ht
    by_cases he : t = 1
    · exact he ▸ hone
    · have ht' : t ∈ C := ⟨Or.inl ht,he⟩
      exact D.inside ht' (D.self t ht')
  · intro x hx
    have h : x ∈ D.union := by_contra fun hn => hx (D.outside hn)
    obtain ⟨t,ht,h⟩ := h
    rw [D.inside ht h]
    exact (hp' t ht x h).2.2.2
  · intro x hu'
    by_cases hx : x ∈ D.union
    · obtain ⟨t,ht,hx⟩ := hx
      rw [D.inside ht hx]
      have h := (hp' t ht x hx).2
      exact ⟨h.1,D.outside (fun hv => h.2.1 (hd hv))⟩
    · rw [D.outside hx,inv_one,one_mul]
      exact ⟨hu',D.outside hx⟩

end K1324.Peel

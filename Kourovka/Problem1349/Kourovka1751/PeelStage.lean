import Kourovka1751.PeelFamily

open Filter Topology Set
noncomputable section
namespace K1751.Peel
universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Meet the local requirements at each center, then intersect the paired
pieces so that the symmetry carries each piece onto its partner. -/
theorem Family.pair [IsTopologicalGroup G] [T2Space G]
    (cov : Covered (Set.univ : Set G)) (P : Pairing G)
    {C : Set G} (hC : ∀ t ∈ C, P.f t ∈ C) (A : Family C)
    (Q : G → G → Prop) (hq : ∀ t ∈ C, ∀ᶠ x in 𝓝 t, Q t x) :
    ∃ D : Family C, D.union ⊆ A.union ∧
      (∀ t ∈ C, ∀ x ∈ D.V t, P.f x ∈ D.V (P.f t)) ∧
      ∀ t ∈ C, ∀ x ∈ D.V t, Q t x := by
  have ex (t : G) (ht : t ∈ C) :
      ∃ W, IsClopen W ∧ t ∈ W ∧ W ⊆ {x : G | x ∈ A.V t ∧ Q t x} := by
    apply peelClopen cov
    exact inter_mem ((A.clopen t ht).isOpen.mem_nhds (A.self t ht)) (hq t ht)
  choose! W hc hs hw using ex
  let V (t : G) := W t ∩ P.f ⁻¹' W (P.f t)
  have hcl : ∀ t ∈ C, IsClopen (V t) := fun t ht =>
    (hc t ht).inter ((hc _ (hC t ht)).preimage P.cont)
  have hself : ∀ t ∈ C, t ∈ V t := fun t ht => ⟨hs t ht, hs _ (hC t ht)⟩
  let D := A.shrink V hcl hself (fun t ht _ hx => (hw t ht hx.1).1)
  refine ⟨D,?_,?_,fun t ht _ hx => (hw t ht hx.1).2⟩
  · rintro x ⟨t,ht,hx⟩
    exact ⟨t,ht,(hw t ht hx.1).1⟩
  · intro t ht x hx
    change x ∈ V t at hx
    change P.f x ∈ V (P.f t)
    exact ⟨hx.2, show P.f (P.f x) ∈ W (P.f (P.f t)) by
      rw [P.invol,P.invol]
      exact hx.1⟩

variable {I : Type u} [LinearOrder I] [OrderBot I] {B : Subgroup G}

def Long (R : Ranks G I B) (F : G → ℕ) (n : ℕ) (t v : G) : Prop :=
  v ∉ B → ∀ h, R.r h ≤ R.r t → n < F (v*h)

/-- Regardless of the chart orientation, removal can be undone by a
right factor of rank at most that of the center. -/
theorem factor_small [IsTopologicalGroup G] (R : Ranks G I B) (P : Pairing G) (hm : Moves B)
    (t : G) : ∀ᶠ x in 𝓝 t, ∃ h, R.r h ≤ R.r t ∧ x = P.cut t x * h := by
  have ht : Tendsto (P.cut t) (𝓝 t) (𝓝 1) := by
    simpa only [P.self] using (P.cut_cont t).tendsto t
  filter_upwards [ht.eventually (hm t)] with x hx
  rcases P.sides t with he|he
  · exact ⟨t, le_rfl, by rw [he]; simp⟩
  · obtain ⟨b,hb,hv⟩ := hx
    refine ⟨t * b, (R.mul _ _).trans (max_le le_rfl ?_), ?_⟩
    · rw [(R.base b).mpr hb]
      exact bot_le
    · rw [← hv, he]
      simp

/-- A single simultaneous step on one layer of scheduled inputs. The gate U
consists of the points at which all preceding steps did nothing. -/
structure Stage (P : Pairing G) (R : Ranks G I B) (F : G → ℕ) (n : ℕ) (U S : Set G) where
  d : G → G
  one : d 1 = 1
  symm : ∀ x, d (P.f x) = P.f (d x)
  pair : ∀ x, P.cut (P.f (d x)) (P.f x) = P.f (P.cut (d x) x)
  near : ∀ x, ∀ᶠ y in 𝓝 x, d y = d x
  hit : ∀ t ∈ S, d t = t
  factor : ∀ x, ∃ h, R.r h ≤ R.r (d x) ∧ x = P.cut (d x) x * h
  grow : ∀ x, d x ≠ 1 → Long R F n (d x) (P.cut (d x) x)
  reset : ∀ x ∈ U, P.cut (d x) x ∈ U ∧ d (P.cut (d x) x) = 1

theorem makeStage [IsTopologicalGroup G] [T2Space G]
    (P : Pairing G) (R : Ranks G I B) (F : G → ℕ)
    (cov : Covered (Set.univ : Set G)) (hm : Moves B)
    (gr : ∀ t n, ∀ᶠ v in 𝓝 (1 : G), Long R F n t v)
    (n : ℕ) (U S : Set G) (hu : U ∈ 𝓝 1) (hs : Expanded S) :
    Nonempty (Stage P R F n U S) := by
  let C := (S ∪ P.f ⁻¹' S) \ {1}
  have hC : ∀ t ∈ C, P.f t ∈ C := by
    intro t ht
    have hne : P.f t ≠ 1 := fun he => ht.2 (P.inj (he.trans P.one.symm))
    simp only [C, Set.mem_sdiff, mem_union, mem_preimage, mem_singleton_iff,
      P.invol] at ht ⊢
    exact ⟨ht.1.symm, hne⟩
  obtain ⟨A,ha⟩ := Family.away cov (peelMerge hs P.cont P.inj)
    (show C ⊆ _ from sdiff_subset) (fun h => h.2 rfl)
  let Q := fun t x => P.cut (P.f t) (P.f x) = P.f (P.cut t x) ∧
    (∃ h, R.r h ≤ R.r t ∧ x = P.cut t x * h) ∧
    P.cut t x ∈ U ∧ P.cut t x ∉ A.union ∧ Long R F n t (P.cut t x)
  have hq (t : G) (_ : t ∈ C) : ∀ᶠ x in 𝓝 t, Q t x := by
    have ht : Tendsto (P.cut t) (𝓝 t) (𝓝 1) := by
      simpa only [P.self] using (P.cut_cont t).tendsto t
    exact (P.pair t).and ((factor_small R P hm t).and (ht.eventually
      ((eventually_mem_set.mpr hu).and
        ((eventually_mem_set.mpr (A.closed.isOpen_compl.mem_nhds ha)).and (gr t n)))))
  obtain ⟨D,hd,hi,hq'⟩ := A.pair cov P hC Q hq
  have hone := D.outside (fun h => ha (hd h))
  refine ⟨⟨D.center,hone,D.symmetry P hC hi,?_,D.near,?_,?_,?_,?_⟩⟩
  · intro x
    by_cases hx : x ∈ D.union
    · obtain ⟨t,ht,hx⟩ := hx
      rw [D.inside ht hx]
      exact (hq' t ht x hx).1
    · rw [D.outside hx, P.one, P.atOne, P.atOne]
  · intro t ht
    by_cases he : t = 1
    · exact he ▸ hone
    · have ht' : t ∈ C := ⟨Or.inl ht,he⟩
      exact D.inside ht' (D.self t ht')
  · intro x
    by_cases hx : x ∈ D.union
    · obtain ⟨t,ht,hx⟩ := hx
      rw [D.inside ht hx]
      exact (hq' t ht x hx).2.1
    · rw [D.outside hx, P.atOne]
      exact ⟨1,le_rfl,(mul_one _).symm⟩
  · intro x hx
    have h : x ∈ D.union := by_contra fun hn => hx (D.outside hn)
    obtain ⟨t,ht,h⟩ := h
    rw [D.inside ht h]
    exact (hq' t ht x h).2.2.2.2
  · intro x hu'
    by_cases hx : x ∈ D.union
    · obtain ⟨t,ht,hx⟩ := hx
      rw [D.inside ht hx]
      have h := (hq' t ht x hx).2.2
      exact ⟨h.1,D.outside (fun hv => h.2.1 (hd hv))⟩
    · rw [D.outside hx,P.atOne]
      exact ⟨hu',D.outside hx⟩

end K1751.Peel

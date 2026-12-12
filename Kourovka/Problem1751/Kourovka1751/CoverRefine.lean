import Kourovka1751.CoverAux

open Filter Topology Set
noncomputable section
namespace K1751.CoverAux
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An identity set with a countable family of local margins. -/
theorem margins {U : Set G} (hu : U ∈ 𝓝 (1 : G)) :
    ∃ (W : Set G) (V : ℕ → Set G), 1 ∈ W ∧ W ⊆ U ∧
      (∀ n, V n ∈ 𝓝 (1 : G)) ∧ ∀ x ∈ W, ∃ n, ∀ y ∈ V n, x * y ∈ W := by
  let N := {s : Set G // s ∈ 𝓝 (1 : G)}
  have next (s : N) : ∃ t : N, ∀ x ∈ t.val, ∀ y ∈ t.val, x * y ∈ s.val := by
    obtain ⟨A, ha, h1, hA⟩ := shrink s.property
    have hi : (fun x : G => x⁻¹) ⁻¹' A ∈ 𝓝 (1 : G) :=
      (ha.preimage continuous_inv).mem_nhds (by simpa using h1)
    refine ⟨⟨A ∩ (fun x : G => x⁻¹) ⁻¹' A, inter_mem (ha.mem_nhds h1) hi⟩, ?_⟩
    intro x hx y hy
    simpa using hA x⁻¹ hx.2 y hy.1
  choose step hstep using next
  let V : ℕ → N := Nat.rec ⟨U, hu⟩ (fun _ s => step s)
  let A : ℕ → Set G := Nat.rec {1} (fun n s => {x | ∃ z ∈ s, ∃ y ∈ (V (n+1)).val, z * y = x})
  have hm (n : ℕ) : ∀ x ∈ A n, ∀ y ∈ (V n).val, x * y ∈ U := by
    induction n with
    | zero =>
      intro x hx y hy
      have hx' : x = 1 := hx
      rw [hx', one_mul]
      exact hy
    | succ n ih =>
      rintro x ⟨z, hz, t, ht, rfl⟩ y hy
      rw [mul_assoc]
      exact ih z hz _ (hstep (V n) _ ht _ hy)
  refine ⟨⋃ i, A i, fun n => (V n).val, mem_iUnion.mpr ⟨0, rfl⟩, ?_,
    fun n => (V n).property, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    simpa using hm n x hn 1 (mem_of_mem_nhds (V n).property)
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨n+1, fun y hy => mem_iUnion.mpr ⟨n+1, x, hn, y, hy, rfl⟩⟩

/-- A cover for all sufficiently small pieces gives one on the original set.
The map φ gives either orientation of the group difference. -/
theorem refineSmall (φ : G → G) (hc : Continuous φ) (s : Set G) {U : Set G}
    (hu : U ∈ 𝓝 (1 : G))
    (h : ∀ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, (φ x)⁻¹ * φ y ∈ U) → Covered t) :
    Covered s := by
  classical
  obtain ⟨A, ho, h1, ha⟩ := shrink hu
  obtain ⟨W, V, hW, hw, hv, hm⟩ := margins (ho.mem_nhds h1)
  let r : G → G → Prop := WellOrderingRel
  have wf : WellFounded (@WellOrderingRel G) := WellOrderingRel.isWellOrder.wf
  let pool (x : G) := {z : G | z⁻¹ * φ x ∈ W}
  have hpool (x : G) : (pool x).Nonempty :=
    ⟨φ x, by simpa [pool] using hW⟩
  let key (x : G) := wf.min _ (hpool x)
  have hk (x : G) : (key x)⁻¹ * φ x ∈ W := wf.min_mem _ (hpool x)
  have hn (x a : G) (hx : a⁻¹ * φ x ∈ W) : ¬ r a (key x) :=
    wf.not_lt_min (pool x) (show a ∈ pool x from hx)
  let D (n : ℕ) := {x ∈ s | ∀ t ∈ V n, (key x)⁻¹ * φ x * t ∈ W}
  apply split s D
  · intro n
    have hi : (fun x : G => x⁻¹) ⁻¹' (V n) ∈ 𝓝 (1 : G) :=
      continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hv n)
    apply combine φ hc (D n) key (inter_mem (hv n) hi)
    · intro x hx y hy he
      rcases trichotomous_of WellOrderingRel (key x) (key y) with hlt | heq | hgt
      · have hy' : (key x)⁻¹ * φ y ∈ W := by
          simpa [mul_assoc] using hx.2 ((φ x)⁻¹ * φ y) he.1
        exact (hn y _ hy' hlt).elim
      · exact heq
      · have hx' : (key y)⁻¹ * φ x ∈ W := by
          simpa [mul_assoc] using hy.2 (((φ x)⁻¹ * φ y)⁻¹) he.2
        exact (hn x _ hx' hgt).elim
    · intro a
      refine h _ (fun _ hx => hx.1.1) ?_
      intro x hx y hy
      have hax : a⁻¹ * φ x ∈ A := by rw [← hx.2]; exact hw (hk x)
      have hay : a⁻¹ * φ y ∈ A := by rw [← hy.2]; exact hw (hk y)
      simpa [mul_assoc] using ha _ hax _ hay
  · intro x hx
    obtain ⟨n, hn'⟩ := hm _ (hk x)
    exact ⟨n, hx, hn'⟩

/-- For one image ultrafilter, either some fixed scale already avoids it,
or countably many small members have at most one common point. -/
theorem avoidOne (hp : Pseudo G) (p : Ultrafilter G) (f : G → G) (s : Set G)
    (h : ∀ t ⊆ s, f ⁻¹' t ∉ p → Covered t) : Covered s := by
  classical
  by_cases hq : ∀ U ∈ 𝓝 (1 : G), ∃ T : Set G, f ⁻¹' T ∈ p ∧
      ∀ x ∈ T, ∀ y ∈ T, x⁻¹ * y ∈ U
  · obtain ⟨U, hu, h₁⟩ := hp
    choose T ht hd using fun n => hq _ (hu n)
    let D : ℕ → Set G := fun k => Nat.casesOn k (s ∩ ⋂ n, T n) (fun n => s \ T n)
    apply split s D
    · intro n
      cases n with
      | zero =>
        apply count
        apply Set.Subsingleton.countable
        intro x hx y hy
        apply inv_mul_eq_one.mp
        exact h₁ _ (fun n => hd n x (mem_iInter.mp hx.2 n) y (mem_iInter.mp hy.2 n))
      | succ n =>
        refine h (s \ T n) sdiff_subset ?_
        apply Ultrafilter.compl_mem_iff_notMem.mp
        apply Filter.mem_of_superset (show f ⁻¹' T n ∈ (p : Filter G) from ht n)
        exact fun _ hx hx' => hx'.2 hx
    · intro x hx
      by_cases hx' : ∀ n, x ∈ T n
      · exact ⟨0, hx, mem_iInter.mpr hx'⟩
      · obtain ⟨n, hn⟩ := not_forall.mp hx'
        exact ⟨n+1, hx, hn⟩
  · push Not at hq
    obtain ⟨U, hu, hn⟩ := hq
    apply refineSmall id continuous_id s hu
    intro t ht hd
    apply h t ht
    intro htp
    obtain ⟨x, hx, y, hy, hxy⟩ := hn t htp
    exact hxy (hd x hx y hy)

theorem avoid (hp : Pseudo G) (f : G → G) (P : Set (Ultrafilter G)) (hf : P.Finite)
    (s : Set G) (h : ∀ t ⊆ s, (∀ p ∈ P, f ⁻¹' t ∉ p) → Covered t) : Covered s := by
  induction P, hf using Set.Finite.induction_on generalizing s with
  | empty => exact h s (Subset.refl _) (by simp)
  | @insert p P _ _ ih =>
    apply avoidOne hp p f s
    intro t ht ht'
    apply ih t
    intro v hv hv'
    refine h v (hv.trans ht) ?_
    intro q hq
    rcases mem_insert_iff.mp hq with rfl | hq
    · exact fun hm => ht' (Filter.mem_of_superset
        (show f ⁻¹' v ∈ (q : Filter G) from hm) (preimage_mono hv))
    · exact hv' q hq

end K1751.CoverAux

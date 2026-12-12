import Poizat.Basic

open Set Filter
open scoped Pointwise

namespace Poizat
variable {G : Type*} [Group G]

private theorem word_mono {S T : Set G} (hST : S ⊆ T) {n m : ℕ} (hnm : n ≤ m) :
    ball n S ⊆ ball m T := by
  apply Set.pow_subset_pow _ (Set.mem_insert 1 _) hnm
  refine Set.insert_subset_insert (Set.union_subset_union hST ?_)
  exact fun _ hy => Set.mem_inv.mpr (hST (Set.mem_inv.mp hy))

theorem support {n : ℕ} {S : Set G} {g : G} (hg : g ∈ ball n S) :
    ∃ t : Finset G, t.card ≤ n ∧ (↑t : Set G) ⊆ S ∧ g ∈ ball n (↑t : Set G) := by
  classical
  induction n generalizing g with
  | zero =>
      refine ⟨∅, le_rfl, by simp, ?_⟩
      simpa [ball] using hg
  | succ n ih =>
      rw [ball, pow_succ, Set.mem_mul] at hg
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      obtain ⟨t, ht, htS, hxt⟩ := ih hx
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · rw [mul_one]
        exact ⟨t, ht.trans (Nat.le_succ _), htS, word_mono Subset.rfl (Nat.le_succ n) hxt⟩
      have expand (a : G)
          (hy' : y ∈ (↑(insert a t) : Set G) ∪ (↑(insert a t) : Set G)⁻¹) :
          x * y ∈ ball (n + 1) (↑(insert a t) : Set G) := by
        rw [ball, pow_succ, Set.mem_mul]
        refine ⟨x, ?_, y, Set.mem_insert_of_mem _ hy', rfl⟩
        apply word_mono (n := n) (S := (↑t : Set G)) _ le_rfl hxt
        rw [Finset.coe_insert]
        exact Set.subset_insert _ _
      rcases hy with hy | hy
      · refine ⟨insert y t, (Finset.card_insert_le y t).trans (Nat.succ_le_succ ht), ?_,
            expand y (Or.inl (Finset.mem_insert_self _ _))⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset hy htS
      · have hy' := Set.mem_inv.mp hy
        refine ⟨insert y⁻¹ t, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht), ?_,
            expand y⁻¹ (Or.inr (Set.mem_inv.mpr (Finset.mem_insert_self _ _)))⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset hy' htS

theorem ball_subset_closure (n : ℕ) (S : Set G) : ball n S ⊆ Subgroup.closure S := by
  induction n with
  | zero =>
      intro g hg
      rw [ball, pow_zero, Set.mem_one] at hg
      rw [hg]
      exact (Subgroup.closure S).one_mem
  | succ n ih =>
      intro g hg
      rw [ball, pow_succ, Set.mem_mul] at hg
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      apply (Subgroup.closure S).mul_mem (ih hx)
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact (Subgroup.closure S).one_mem
      rcases hy with hy | hy
      · exact Subgroup.subset_closure hy
      · exact (Subgroup.closure S).inv_mem_iff.mp (Subgroup.subset_closure (Set.mem_inv.mp hy))

/-- Every element can be generated using finitely many letters from any member
of the ultrafilter, together with the fixed finite set. -/
private theorem finite_letters (h : Fast G) {F₀ : Set G} {p : Ultrafilter G}
    (hp : Good F₀ p) {A : Set G} (hA : A ∈ p) (g : G) :
    A.Infinite ∧ ∃ t : Finset G, (↑t : Set G) ⊆ F₀ ∪ A ∧
      g ∈ Subgroup.closure (↑t : Set G) := by
  have hinf : A.Infinite := by
    intro hfin
    have h₁ : A ∩ Aᶜ ∈ p := Filter.inter_mem (f := p.toFilter) hA (hp.2.1 A hfin)
    obtain ⟨x, hx, hxc⟩ := Ultrafilter.nonempty_of_mem h₁
    exact hxc hx
  refine ⟨hinf, ?_⟩
  obtain ⟨k, hk⟩ := h (F₀ ∪ A) (hinf.mono Set.subset_union_right) (hp.2.2 A hA)
  have hg : g ∈ ball k (F₀ ∪ A) := hk.symm ▸ Set.mem_univ g
  obtain ⟨t, _, ht, hgt⟩ := support hg
  exact ⟨t, ht, ball_subset_closure k _ hgt⟩

/-- A finite set bigger than the original fixed set may be needed to make the
word-length bound uniform over all members of the ultrafilter. -/
theorem uniform [Countable G] [Infinite G] (h : Fast G) {F₀ : Set G}
    {p : Ultrafilter G} (hp : Good F₀ p) :
    ∃ (F : Set G) (m : ℕ), F.Finite ∧ 0 < m ∧ ∀ A ∈ p, ball m (F ∪ A) = Set.univ := by
  classical
  by_contra hno
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have bad (i : ℕ) (P : Set G) (hP : P.Finite) :
      ∃ A ∈ p, ball (i + 1) (P ∪ A) ≠ Set.univ := by
    by_contra hbad
    refine hno ⟨P, i + 1, hP, Nat.succ_pos i, ?_⟩
    intro A hA
    exact by_contra fun hmiss => hbad ⟨A, hA, hmiss⟩
  -- The first coordinate is the current prefix. The second is the set
  -- from which all further letters must be taken.
  let State := {s : Set G × Set G // s.1.Finite ∧ F₀ ⊆ s.1 ∧ s.2 ∈ p}
  let P : State → Set G := fun s => s.val.1
  let A : State → Set G := fun s => s.val.2
  let W : State → Set G := fun s => P s ∪ A s
  have advance (i : ℕ) (s : State) : ∃ t : State,
      P s ⊆ P t ∧ (∃ x ∈ P t, x ∉ P s) ∧ e i ∈ Subgroup.closure (P t) ∧
      W t ⊆ W s ∧ ball (i + 1) (W t) ≠ Set.univ := by
    obtain ⟨B, hB, hmiss⟩ := bad i (P s) s.property.1
    have hC : A s ∩ B ∈ p :=
      Filter.inter_mem (f := p.toFilter) s.property.2.2 hB
    obtain ⟨hinf, u, hu, hgen⟩ := finite_letters h hp hC (e i)
    obtain ⟨x, hx, hxf⟩ := hinf.exists_notMem_finite s.property.1
    let R : Set G := insert x (P s ∪ (↑u : Set G))
    have hPR : P s ⊆ R := Set.subset_union_left.trans (Set.subset_insert _ _)
    have huR : (↑u : Set G) ⊆ R := Set.subset_union_right.trans (Set.subset_insert _ _)
    have hR : R.Finite := (s.property.1.union u.finite_toSet).insert x
    let t : State := ⟨(R, A s ∩ B), hR, s.property.2.1.trans hPR, hC⟩
    have hWt : W t ⊆ P s ∪ (A s ∩ B) := by
      refine Set.union_subset ?_ Set.subset_union_right
      exact Set.insert_subset (Or.inr hx) (Set.union_subset Set.subset_union_left
        (hu.trans (Set.union_subset_union s.property.2.1 Subset.rfl)))
    refine ⟨t, hPR, ⟨x, Set.mem_insert x _, hxf⟩, Subgroup.closure_mono huR hgen, ?_, ?_⟩
    · exact hWt.trans (Set.union_subset_union Subset.rfl Set.inter_subset_left)
    · intro heq
      apply hmiss
      apply Set.eq_univ_of_univ_subset
      rw [← heq]
      exact word_mono (hWt.trans (Set.union_subset_union Subset.rfl Set.inter_subset_right))
        le_rfl
  choose nextState hnext using advance
  let start : State := ⟨(F₀, Set.univ), hp.1, Subset.rfl, Filter.univ_mem (f := p.toFilter)⟩
  let c : ℕ → State := Nat.rec start nextState
  have step (i : ℕ) :
      P (c i) ⊆ P (c (i + 1)) ∧ (∃ x ∈ P (c (i + 1)), x ∉ P (c i)) ∧
      e i ∈ Subgroup.closure (P (c (i + 1))) ∧ W (c (i + 1)) ⊆ W (c i) ∧
      ball (i + 1) (W (c (i + 1))) ≠ Set.univ := hnext i (c i)
  have hP : Monotone (fun i => P (c i)) := monotone_nat_of_le_succ fun i => (step i).1
  have hW : Antitone (fun i => W (c i)) :=
    antitone_nat_of_succ_le fun i => (step i).2.2.2.1
  let S := ⋃ i, P (c i)
  have hPS (i : ℕ) : P (c i) ⊆ S := Set.subset_iUnion (fun j => P (c j)) i
  have hSW (i : ℕ) : S ⊆ W (c i) := by
    refine Set.iUnion_subset fun j => ?_
    rcases le_total j i with hji | hij
    · exact (hP hji).trans Set.subset_union_left
    · exact (show P (c j) ⊆ W (c j) from Set.subset_union_left).trans (hW hij)
  have hSinfinite : S.Infinite := by
    choose x hx hne using fun i => (step i).2.1
    have hlt {i j : ℕ} (hij : i < j) : x i ≠ x j := by
      intro hxeq
      apply hne j
      rw [← hxeq]
      exact hP hij (hx i)
    have hinj : Function.Injective x := by
      intro i j hxeq
      by_contra hij
      rcases Nat.lt_or_gt_of_ne hij with hij | hji
      · exact hlt hij hxeq
      · exact hlt hji hxeq.symm
    exact (Set.infinite_range_of_injective hinj).mono
      (Set.range_subset_iff.mpr fun i => hPS (i + 1) (hx i))
  have hSgen : Subgroup.closure S = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro g
    obtain ⟨i, rfl⟩ := he g
    exact Subgroup.closure_mono (hPS (i + 1)) (step i).2.2.1
  obtain ⟨n, hn⟩ := h S hSinfinite hSgen
  apply (step n).2.2.2.2
  apply Set.eq_univ_of_univ_subset
  rw [← hn]
  exact word_mono (hSW (n + 1)) (Nat.le_succ n)

end Poizat

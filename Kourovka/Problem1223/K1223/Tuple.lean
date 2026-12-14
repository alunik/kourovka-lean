import Mathlib

namespace K1223

private theorem list_as_tuple {α : Type} {k : ℕ} (l : List α) (hl : l.length = k) :
    ∃ x : Fin k → α, l = List.ofFn x := by
  subst k
  exact ⟨l.get, l.ofFn_get.symm⟩

/-- Every listing of a fixed support of size k can be read as a permutation of
the indices of a given listing. -/
private theorem reindex_listing {α : Type} [DecidableEq α] {k : ℕ} (x y : Fin k → α)
    (hy : (List.ofFn y).Nodup)
    (hs : (List.ofFn y).toFinset = (List.ofFn x).toFinset) :
    ∃ σ : Equiv.Perm (Fin k), y = fun i => x (σ i) := by
  have mem : ∀ i, ∃ j, x j = y i := by
    intro i
    apply List.mem_ofFn.mp
    exact (List.toFinset.ext_iff.mp hs (y i)).mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
  choose f hf using mem
  have inj : Function.Injective f := by
    intro i j h
    apply List.nodup_ofFn.mp hy
    rw [← hf i, ← hf j, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    funext fun i => (hf i).symm⟩

variable {G : Type} [Group G] [DecidableEq G]

/-- A tuple with a unique product among position reorderings is equivalent to
a support and a product admitting exactly one repetition-free listing. -/
theorem tuple_iff (k : ℕ) :
    (∃ x : Fin k → G, ∀ σ : Equiv.Perm (Fin k),
      (List.ofFn (fun i => x (σ i))).prod = (List.ofFn x).prod → σ = 1) ↔
    (∃ (S : Finset G) (g : G), S.card = k ∧
      ∃! l : List G, l.Nodup ∧ l.toFinset = S ∧ l.prod = g) := by
  constructor
  · rintro ⟨x, hx⟩
    have hd : (List.ofFn x).Nodup := by
      apply List.nodup_ofFn.mpr
      intro i j hij
      have hswap := hx (Equiv.swap i j) (by
        rw [show (fun u => x (Equiv.swap i j u)) = x from
          funext (Equiv.apply_swap_eq_self hij)])
      have e : Equiv.swap i j i = i := congrArg (fun σ : Equiv.Perm (Fin k) => σ i) hswap
      simpa only [Equiv.swap_apply_left] using e.symm
    have hc : (List.ofFn x).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hd, List.length_ofFn]
    refine ⟨_, _, hc, List.ofFn x, ⟨hd, rfl, rfl⟩, ?_⟩
    rintro l ⟨hl, hs, hp⟩
    have hlen : l.length = k := by
      rw [← List.toFinset_card_of_nodup hl, hs, hc]
    obtain ⟨y, rfl⟩ := list_as_tuple l hlen
    obtain ⟨σ, e⟩ := reindex_listing x y hl hs
    rw [e] at hp ⊢
    rw [hx σ hp]
    rfl
  · rintro ⟨S, g, hc, l, ⟨hl, hs, hp⟩, hu⟩
    have hlen : l.length = k := by
      rw [← List.toFinset_card_of_nodup hl, hs, hc]
    obtain ⟨x, rfl⟩ := list_as_tuple l hlen
    refine ⟨x, ?_⟩
    intro σ hσ
    have perm : List.Perm (List.ofFn (fun i => x (σ i))) (List.ofFn x) :=
      σ.ofFn_comp_perm x
    have eq := hu _ ⟨perm.nodup_iff.mpr hl,
      (List.toFinset_eq_of_perm _ _ perm).trans hs, hσ.trans hp⟩
    have same := List.ofFn_injective eq
    exact Equiv.ext fun i => (List.nodup_ofFn.mp hl) (congrFun same i)

/-- Replacing a prefix by a different listing of the same support and product
would also give a different listing of the original full support and product. -/
theorem rigid_down {k j : ℕ} (hj : j ≤ k) (x : Fin k → G)
    (hx : ∀ σ : Equiv.Perm (Fin k),
      (List.ofFn (fun i => x (σ i))).prod = (List.ofFn x).prod → σ = 1) :
    ∃ y : Fin j → G, ∀ τ : Equiv.Perm (Fin j),
      (List.ofFn (fun i => y (τ i))).prod = (List.ofFn y).prod → τ = 1 := by
  apply (tuple_iff (G := G) j).mpr
  obtain ⟨S, g, hc, l, ⟨hl, hs, hp⟩, hu⟩ := (tuple_iff (G := G) k).mp ⟨x, hx⟩
  have hlen : l.length = k := by
    rw [← List.toFinset_card_of_nodup hl, hs, hc]
  let a := l.take j
  let b := l.drop j
  have hab : a ++ b = l := List.take_append_drop j l
  have hab_nd : (a ++ b).Nodup := hab.symm ▸ hl
  have ha : a.Nodup := (List.nodup_append.mp hab_nd).1
  have hac : a.toFinset.card = j := by
    rw [List.toFinset_card_of_nodup ha, List.length_take, hlen, Nat.min_eq_left hj]
  refine ⟨a.toFinset, a.prod, hac, a, ⟨ha, rfl, rfl⟩, ?_⟩
  rintro q ⟨hq, hqs, hqp⟩
  have perm : List.Perm (q ++ b) l := by
    exact ((List.perm_of_nodup_nodup_toFinset_eq hq ha hqs).append_right b).trans
      (List.Perm.of_eq hab)
  have prod : (q ++ b).prod = g := by
    rw [List.prod_append, hqp, ← List.prod_append, hab, hp]
  have eq := hu _ ⟨perm.nodup_iff.mpr hl, (List.toFinset_eq_of_perm _ _ perm).trans hs, prod⟩
  exact List.append_cancel_right (eq.trans hab.symm)

end K1223

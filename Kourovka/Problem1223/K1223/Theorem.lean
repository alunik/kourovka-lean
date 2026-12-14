import K1223.Rows
import K1223.Tuple
import K1223.Lower

/-! The maximum from the row recurrence is the last length at which a tuple
admits no nontrivial reordering with the same product. -/

set_option autoImplicit false
namespace K1223

section
variable (G : Type) [Group G] [DecidableEq G] [Fintype G]

theorem rigid_iff_le (k : ℕ) (hk : 0 < k) :
    (∃ x : Fin k → G, ∀ σ : Equiv.Perm (Fin k),
      (List.ofFn (fun i => x (σ i))).prod = (List.ofFn x).prod → σ = 1) ↔
      k ≤ degree G := by
  rw [le_degree G hk]
  constructor
  · intro h
    obtain ⟨S, g, hs, hu⟩ := (tuple_iff (G := G) k).mp h
    exact ⟨S, g, hs.ge, (row_one S g).mpr hu⟩
  · rintro ⟨S, g, hs, ho⟩
    obtain ⟨x, hx⟩ := (tuple_iff (G := G) S.card).mpr ⟨S, g, rfl, (row_one S g).mp ho⟩
    exact rigid_down hs x hx

theorem least_length :
    IsLeast {k : ℕ | 2 ≤ k ∧ ∀ x : Fin k → G, ∃ σ : Equiv.Perm (Fin k),
      σ ≠ 1 ∧ (List.ofFn (fun i => x (σ i))).prod = (List.ofFn x).prod} (degree G + 1) := by
  have h1 : 1 ≤ degree G :=
    (rigid_iff_le G 1 (by decide)).mp ⟨fun _ => 1, fun σ _ => Subsingleton.elim _ _⟩
  constructor
  · refine ⟨Nat.succ_le_succ h1, ?_⟩
    intro x
    by_contra h
    apply Nat.not_succ_le_self (degree G)
    refine (rigid_iff_le G _ (Nat.succ_pos _)).mp ⟨x, ?_⟩
    intro σ hσ
    by_contra hne
    exact h ⟨σ, hne, hσ⟩
  · rintro k ⟨hk, hp⟩
    apply Nat.succ_le_of_lt
    by_contra! h
    obtain ⟨x, hx⟩ := (rigid_iff_le G k (by omega)).mpr h
    obtain ⟨σ, hne, heq⟩ := hp x
    exact hne (hx σ heq)

end

/-- A central binomial coefficient is unnecessary: bound every summand by the lcm. -/
private theorem two_pow_via_lcm (r : ℕ) :
    2 ^ r ≤ (r + 1) * Nat.lcmUpto r := by
  rw [← Nat.sum_range_choose]
  have h (i : ℕ) (hi : i ∈ Finset.range (r + 1)) : r.choose i ≤ Nat.lcmUpto r := by
    have hip := Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    apply Nat.le_of_dvd (Nat.lcmUpto_pos r)
    apply (Nat.factorization_le_iff_dvd hip.ne' (Nat.lcmUpto_ne_zero r)).mp
    intro p
    by_cases hp : Nat.Prime p
    · rw [Nat.factorization_lcmUpto r hp]
      exact Nat.factorization_choose_le_log
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  simpa only [Finset.card_range, smul_eq_mul] using
    Finset.sum_le_card_nsmul _ _ _ h

theorem growth (n r k : ℕ) (hk : 0 < k) (hn : r ^ 3 ≤ n)
    (hb : (r + 1) * k ^ 3 ≤ 2 ^ r) : k < degree (Equiv.Perm (Fin n)) + 1 := by
  have hgrid : (∑ m ∈ Finset.Icc 1 r, m ^ 2) ≤ n := by
    calc
      _ ≤ (Finset.Icc 1 r).card • (r ^ 2) :=
        Finset.sum_le_card_nsmul _ _ _ (fun m hm =>
          Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2)
      _ = r ^ 3 := by rw [Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring
      _ ≤ n := hn
  have hl : k ^ 3 ≤ Nat.lcmUpto r :=
    Nat.le_of_mul_le_mul_left (hb.trans (two_pow_via_lcm r)) (Nat.succ_pos _)
  exact Nat.lt_succ_of_le ((rigid_iff_le (Equiv.Perm (Fin n)) k hk).mp
    (block_rigid n (Finset.Icc 1 r) k (fun _ hm => (Finset.mem_Icc.mp hm).1) hk hgrid hl))

/-- Kourovka Notebook 12.23, with the modular construction as a lower bound.
All inputs to the finite recurrence are given explicitly in this statement. -/
theorem kourovka_12_23 :
    ∀ n : ℕ,
      let G := Equiv.Perm (Fin n)
      let b : ℕ → Finset G → G → ℕ :=
        Nat.rec (motive := fun _ => Finset G → G → ℕ)
          (fun _ g => if g = 1 then 1 else 0)
          (fun _ prev S g => min 2 (∑ a ∈ S, prev (S.erase a) (a⁻¹ * g)))
      let d := (Finset.univ : Finset G).powerset.sup fun S =>
        (Finset.univ : Finset G).sup fun g => if b S.card S g = 1 then S.card else 0
      IsLeast {k : ℕ | 2 ≤ k ∧ ∀ x : Fin k → G, ∃ σ : Equiv.Perm (Fin k),
        σ ≠ 1 ∧ (List.ofFn (fun i => x (σ i))).prod = (List.ofFn x).prod} (d + 1) ∧
      (∀ (M : Finset ℕ) (k : ℕ), (∀ m ∈ M, 0 < m) → 0 < k →
        (∑ m ∈ M, m ^ 2) ≤ n → k ^ 3 ≤ M.lcm id → k < d + 1) ∧
      (∀ (r k : ℕ), 0 < k → r ^ 3 ≤ n → (r + 1) * k ^ 3 ≤ 2 ^ r → k < d + 1) := by
  intro n
  refine ⟨least_length (Equiv.Perm (Fin n)), ?_, growth n⟩
  intro M k hM hk hn hl
  exact Nat.lt_succ_of_le ((rigid_iff_le (Equiv.Perm (Fin n)) k hk).mp
    (block_rigid n M k hM hk hn hl))

end K1223

import Budkin.Types

namespace Budkin

set_option synthInstance.maxSize 1024 in
/-- On three colors a permutation preserves or reverses every step. -/
private theorem color_direction (σ : C → C) (h : Function.Injective σ) :
    (∀ c : C, σ (c+1) = σ c + 1) ∨ (∀ c : C, σ c = σ (c+1) + 1) := by
  have triples : ∀ a b c : C, a ≠ b → b ≠ c → a ≠ c →
      (b = a+1 ∧ c = b+1 ∧ a = c+1) ∨ (a = b+1 ∧ b = c+1 ∧ c = a+1) := by decide
  have colors : ∀ c : C, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  have h3 := triples (σ 0) (σ 1) (σ 2) (h.ne (by decide)) (h.ne (by decide)) (h.ne (by decide))
  rcases h3 with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · left
    intro c
    rcases colors c with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · right
    intro c
    rcases colors c with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- A closed walk advancing by one at each step has length divisible by the modulus. -/
private theorem walk_length {n m : ℕ} (t : J n → ZMod (2^m))
    (hs : ∀ i, t (i.1+1,i.2+1) = t i + 1) : m ≤ n := by
  have walk (a : ℕ) : t ((a : C),(a : ZMod (2^n))) = t (0,0) + a := by
    induction a with
    | zero => simp
    | succ a ih =>
      simp only [Nat.cast_succ]
      rw [hs ((a : C),(a : ZMod (2^n))), ih, add_assoc]
  have hn : ((↑(3 * 2^n : ℕ)) : ZMod (2^n)) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod (2^n)) (2^n) _).mpr (dvd_mul_left _ _)
  have h3 : ((↑(3 * 2^n : ℕ)) : C) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 3) 3 _).mpr (dvd_mul_right _ _)
  have ha := walk (3 * 2^n)
  rw [hn, h3] at ha
  have hz : ((↑(3 * 2^n : ℕ)) : ZMod (2^m)) = 0 :=
    add_left_cancel (ha.symm.trans (add_zero _).symm)
  have hd : 2^m ∣ 3 * 2^n := (CharP.cast_eq_zero_iff (ZMod (2^m)) (2^m) _).mp hz
  by_contra! hm
  have hd' : 2^(n+1) ∣ 3 * 2^n := dvd_trans (pow_dvd_pow 2 hm) hd
  obtain ⟨k,hk⟩ := hd'
  rw [pow_succ, Nat.mul_comm 3, Nat.mul_assoc] at hk
  have : 3 = 2*k := Nat.eq_of_mul_eq_mul_left (by positivity) hk
  omega

/-- Color sums and the vanishing determinants on nonedges force a map of cycles. -/
theorem cycle {n m : ℕ} (u : J n → J m → F) (σ : C → C)
    (hs : ∀ i c, (∑ t : ZMod (2^m), u i (σ c, t)) = if i.1 = c then 1 else 0)
    (hc : ∀ i j, adj i j → ∀ r s, ¬ adj r s → u i r * u j s = u j r * u i s) :
    m ≤ n := by
  have hi : Function.Injective σ := by
    intro c d h
    by_contra hcd
    have h1 := hs (c,0) c
    have h0 := hs (c,0) d
    simp [h] at h1
    simp [hcd] at h0
    exact (show (1 : F) ≠ 0 by decide) (h1.symm.trans h0)
  have exists_point (i : J n) : ∃ t : ZMod (2^m), u i (σ i.1, t) ≠ 0 := by
    by_contra! h
    have h1 := hs i i.1
    simp [h] at h1
    exact (show (0 : F) ≠ 1 by decide) h1
  choose t ht using exists_point
  let g (i : J n) : J m := (σ i.1, t i)
  have cross (i j : J n) (hij : adj i j) : u j (g i) = 0 := by
    have hne : j.1 ≠ i.1 := by
      rcases hij with hj | hh
      · rw [hj]
        simp
      · rw [hh]
        simp
    have he : u i (g i) * (∑ r : ZMod (2^m), u j (σ i.1,r)) =
        u j (g i) * (∑ r : ZMod (2^m), u i (σ i.1,r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply hc i j hij
      simp [adj, g]
    rw [hs, hs, ite_eq_right hne, ite_eq_left rfl, mul_zero, mul_one] at he
    exact he.symm
  have edge (i j : J n) (hij : adj i j) : adj (g i) (g j) := by
    by_contra hn
    have he := hc i j hij (g i) (g j) hn
    rw [cross i j hij, zero_mul] at he
    have nz : ∀ x y : F, x ≠ 0 → y ≠ 0 → x*y ≠ 0 := by decide
    exact nz _ _ (ht i) (ht j) he
  have no_reverse : ∀ a b : C, a = b+1 → b = a+1 → False := by decide
  rcases color_direction σ hi with hf | hb
  · apply walk_length t
    intro i
    rcases edge i (i.1+1,i.2+1) (Or.inl rfl) with h | h
    · exact congrArg Prod.snd h
    · exact False.elim (no_reverse _ _ (hf i.1) (congrArg Prod.fst h))
  · apply walk_length (fun i => -t i)
    intro i
    rcases edge i (i.1+1,i.2+1) (Or.inl rfl) with h | h
    · exact False.elim (no_reverse _ _ (hb i.1) (congrArg Prod.fst h))
    · have h' : t i = t (i.1+1,i.2+1) + 1 := congrArg Prod.snd h
      rw [h']
      abel

end Budkin

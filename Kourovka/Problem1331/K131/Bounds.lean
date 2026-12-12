import K131.Defs
namespace K131

theorem palette {n s : ℕ} (hs : s ≤ n) :
    n ^ s ≤ n.choose s * s ^ s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    obtain _|n := n
    · omega
    have hsn : s ≤ n := by omega
    by_cases h : s = 0
    · simp [h]
    have aux : (n+1)^s ≤ n.choose s * (s+1)^s := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero h) s)
      calc
        (n+1)^s * s^s = ((n+1)*s)^s := (mul_pow _ _ _).symm
        _ ≤ (n * (s+1))^s := Nat.pow_le_pow_left (by nlinarith) _
        _ = n^s * (s+1)^s := mul_pow _ _ _
        _ ≤ (n.choose s * s^s) * (s+1)^s := Nat.mul_le_mul_right _ (ih hsn)
        _ = _ := by ring
    calc
      (n+1)^(s+1) = (n+1)^s * (n+1) := pow_succ _ _
      _ ≤ n.choose s * (s+1)^s * (n+1) := Nat.mul_le_mul_right _ aux
      _ = (n+1) * n.choose s * (s+1)^s := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq, pow_succ (s+1) s]; ring

theorem bases_bound (n l m k B : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hl : l = 8*k) (hs : l^l ≤ n) (hm : m ≤ n^2) (hB : n ≤ B^k) :
    n^(l*m) ≤ ((B.choose l).choose m)^(2*k) := by
  have H : n^8 ≤ B^l := by
    rw [hl, mul_comm 8, pow_mul]
    exact Nat.pow_le_pow_left hB _
  have hlB : l ≤ B := (Nat.pow_le_pow_iff_left (by omega : l ≠ 0)).mp
    (hs.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) n).trans H))
  have h₁ : n^7 ≤ B.choose l := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    calc
      n^7 * n = n^8 := by ring
      _ ≤ B^l := H
      _ ≤ B.choose l * l^l := palette hlB
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  have hmB := hm.trans ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 7)).trans h₁)
  have h₂ : (n^5)^m ≤ (B.choose l).choose m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (n^2)^m by positivity)
    calc
      (n^5)^m * (n^2)^m = (n^7)^m := by rw [← mul_pow, ← pow_add]
      _ ≤ (B.choose l)^m := Nat.pow_le_pow_left h₁ _
      _ ≤ (B.choose l).choose m * m^m := palette hmB
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  refine le_trans ?_ (Nat.pow_le_pow_left h₂ (2*k))
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  rw [hl]
  nlinarith

end K131

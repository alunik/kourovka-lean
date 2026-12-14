import K1254.Abelian

namespace K1254

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

theorem ties_unique (N : CSub A) (x y : A) (p q : ℕ) (hx : x ∉ N.1)
    (hp : (p+1) • x - y ∈ N.1) (hq : (q+1) • x - y ∈ N.1) : p = q := by
  have no_pair {m n : ℕ} (hlt : m < n)
      (hm : m • x - y ∈ N.1) (hn : n • x - y ∈ N.1) : False := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n from hlt)
    have he : n = (k + 1) + m := by
      rw [hk, Nat.add_assoc, Nat.add_comm 1 k, Nat.add_comm m]
    have h := N.1.sub_mem hn hm
    rw [sub_sub_sub_cancel_right, he, add_nsmul, add_sub_cancel_right] at h
    exact hx (cancel_mem x N k h)
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact (no_pair (Nat.succ_lt_succ h) hp hq).elim
  · exact h
  · exact (no_pair (Nat.succ_lt_succ h) hq hp).elim

omit [IsOrderedAddMonoid A] in
theorem ties_forward (N : CSub A) (x y z : A) (p : ℕ)
    (hxy : x-y ∈ N.1) (hxz : (p+1) • x - z ∈ N.1) : (p+1) • y - z ∈ N.1 := by
  have h := N.1.sub_mem hxz (N.1.nsmul_mem hxy (p+1))
  rwa [nsmul_sub, sub_sub_sub_cancel_left] at h

theorem ties_back (N : CSub A) (x y z : A) (p : ℕ)
    (hxz : (p+1) • x - z ∈ N.1) (hyz : (p+1) • y - z ∈ N.1) : x-y ∈ N.1 := by
  have h := N.1.sub_mem hxz hyz
  rw [sub_sub_sub_cancel_right, ← nsmul_sub] at h
  exact cancel_mem (x-y) N p h

end K1254


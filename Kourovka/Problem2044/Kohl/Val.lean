import Kohl.Basic

namespace Kohl

theorem split_prime (p : ℤ) (hp : 1 < p) (x : ℤ) (hx : x ≠ 0) :
    ∃ (a : ℕ) (u : ℤ), ¬ p ∣ u ∧ x = p^a * u := by
  by_cases h : p ∣ x
  · obtain ⟨y,rfl⟩ := h
    have hy : y ≠ 0 := by intro he; simp [he] at hx
    have lt : y.natAbs < (p * y).natAbs := by
      rw [Int.natAbs_mul]
      have pp : 1 < p.natAbs := by omega
      have yy : 0 < y.natAbs := by omega
      nlinarith
    obtain ⟨a,u,hu,he⟩ := split_prime p hp y hy
    exact ⟨a+1,u,hu,by rw [he,pow_succ]; ring⟩
  · exact ⟨0,x,h,by simp⟩
termination_by x.natAbs

private theorem decomposition (x : ℤ) :
    ∃ a : ℕ, x ≠ 0 → ∃ u : ℤ, ¬ 2 ∣ u ∧ x = 2^a * u := by
  by_cases hx : x = 0
  · exact ⟨0, fun h => (h hx).elim⟩
  obtain ⟨a,u,hu,e⟩ := split_prime 2 (by decide) x hx
  exact ⟨a,fun _ => ⟨u,hu,e⟩⟩

noncomputable def vtwo (x : ℤ) : ℕ := (decomposition x).choose

theorem decomp (x : ℤ) (hx : x ≠ 0) :
    ∃ u : ℤ, ¬ 2 ∣ u ∧ x = 2 ^ vtwo x * u := (decomposition x).choose_spec hx

private theorem exponent_le {u v : ℤ} {a b : ℕ} (hu : ¬ 2 ∣ u)
    (he : (2:ℤ)^a * u = 2^b * v) : b ≤ a := by
  by_contra! h
  let c := b - (a+1)
  have hb : b = a + (c+1) := by dsimp [c]; omega
  rw [hb, pow_add, mul_assoc] at he
  have he' := mul_left_cancel₀ (by positivity : (2:ℤ)^a ≠ 0) he
  rw [pow_succ] at he'
  apply hu
  exact ⟨2^c * v,by rw [he']; ring⟩

theorem vtwo_eq (x u : ℤ) (a : ℕ) (hu : ¬ 2 ∣ u) (hx : x = 2^a * u) :
    vtwo x = a := by
  have h0 : u ≠ 0 := by intro h; exact hu (by simp [h])
  obtain ⟨v,hv,h⟩ := decomp x (by rw [hx]; exact mul_ne_zero (by positivity) h0)
  exact Nat.le_antisymm (exponent_le hu (hx.symm.trans h)) (exponent_le hv (h.symm.trans hx))

private theorem mod4pow (n : ℕ) : (5:ℤ)^n % 4 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem oddPow (d : ℕ) (hd : ¬ 2 ∣ d) : (5:ℤ)^d % 8 = 5 := by
  have aux (k : ℕ) : (5:ℤ)^(2*k+1) % 8 = 5 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, pow_succ, pow_succ]
      omega
  rw [show d = 2*(d/2)+1 by omega]
  exact aux _

private theorem rawVal (d j : ℕ) (hd : ¬ 2 ∣ d) :
    ∃ u : ℤ, ¬ 2 ∣ u ∧ (5:ℤ)^(2^j * d) - 1 = 2^(j+2)*u := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    have h := oddPow d hd
    refine ⟨(5^d-1)/4, by omega, ?_⟩
    norm_num
    omega
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    let z := (5:ℤ)^(2^j*d)
    have hz : z % 4 = 1 := mod4pow _
    let v := (z+1)/2
    have he' : z+1=2*v := by dsimp [v]; omega
    have hv : ¬ 2 ∣ v := by dsimp [v]; omega
    refine ⟨u*v, ?_, ?_⟩
    · have hm : (u * v) % 2 = 1 := by
        rw [Int.mul_emod, show u % 2 = 1 by omega, show v % 2 = 1 by omega]
        decide
      omega
    · rw [show 2^(j+1)*d = 2^j*d*2 by ring, pow_mul]
      change z^2 - 1 = _
      change z - 1 = _ at he
      rw [show z^2-1 = (z-1)*(z+1) by ring, he, he', show j+1+2 = j+2+1 by omega,
        pow_succ _ (j+2)]
      ring

theorem lte (d j : ℕ) (hd : ¬ 2 ∣ d) :
    vtwo ((5 : ℤ)^(2^j * d) - 1) = j + 2 := by
  obtain ⟨u,hu,h⟩ := rawVal d j hd
  exact vtwo_eq _ u _ hu h

private theorem grows (k n : ℕ) : (2:ℤ)^(n+1) ∣ (5:ℤ)^(2^n*k)-1 := by
  induction n with
  | zero => simp only [pow_zero,one_mul]; have h := mod4pow k; omega
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    have ht : 2 ∣ (5:ℤ)^(2^n*k)+1 := by have := mod4pow (2^n*k); omega
    obtain ⟨v,hv⟩ := ht
    refine ⟨u*v, ?_⟩
    rw [show 2^(n+1)*k = 2^n*k*2 by ring, pow_mul,
      show ((5:ℤ)^(2^n*k))^2-1 = (5^(2^n*k)-1)*(5^(2^n*k)+1) by ring,hu,hv,
      pow_succ _ (n+1)]
    ring

theorem settles (t : ℤ) (ht : t ≠ 1) (k : ℕ) (_hk : 0 < k) (n : ℕ)
    (hn : vtwo (t - 1) ≤ n) :
    vtwo (5 ^ (2^n * k) * t - 1) = vtwo (t - 1) := by
  obtain ⟨u,hu,he⟩ := decomp (t-1) (by omega)
  obtain ⟨v,hv⟩ := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.succ_le_succ hn)) (grows k n)
  rw [pow_succ] at hv
  apply vtwo_eq _ (u+2*(v*t))
  · omega
  · calc
      _ = (t-1)+(5^(2^n*k)-1)*t := by ring
      _ = _ := by
        conv_lhs => rw [he,hv]
        ring

end Kohl

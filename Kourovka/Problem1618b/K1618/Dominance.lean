import K1618.Target

/-! The shift dominates every power of a surviving lamp in a bi-ordered quotient. -/
namespace K1618
variable {G : Type} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

private theorem pos_conj (s : G) {x : G} (hx : 1 < x) : 1 < s*x*s⁻¹ := by
  simpa using mul_lt_mul_left (mul_lt_mul_right hx s) s⁻¹

private theorem dominates_factor (s h : G) : |h|ₘ ≤ |doubleConj s h|ₘ := by
  rcases lt_trichotomy 1 h with hp | e | hn
  · rw [mabs_of_one_le hp.le]
    exact le_trans (by simpa only [doubleConj, mul_one] using (mul_lt_mul_right (pos_conj s hp) h).le)
      (le_mabs_self (doubleConj s h))
  · simp [← e, doubleConj]
  · rw [mabs_of_le_one hn.le]
    apply le_trans _ (inv_le_mabs (doubleConj s h))
    rw [inv_le_inv_iff]
    have hneg : s*h*s⁻¹ < 1 := by
      simpa using mul_lt_mul_left (mul_lt_mul_right hn s) s⁻¹
    simpa [doubleConj] using (mul_lt_mul_right hneg h).le

private theorem expander (s T v : G) (hv : 1 < |v|ₘ)
    (e : T*v*T⁻¹ = doubleConj s v * v) : |v|ₘ ^ 2 < T * |v|ₘ * T⁻¹ := by
  have aux : T * |v|ₘ * T⁻¹ = |v|ₘ * (s * |v|ₘ * s⁻¹) * |v|ₘ := by
    rcases le_total 1 v with h|h
    · rw [mabs_of_one_le h]; exact e
    · rw [mabs_of_le_one h]
      have hi := congrArg Inv.inv e
      simpa only [doubleConj, mul_inv_rev, inv_inv, mul_assoc] using hi
  rw [aux, sq]
  apply mul_lt_mul_left
  simpa using mul_lt_mul_right (pos_conj s hv) |v|ₘ

private theorem bound_from_generators {h t x : G} (hg : Subgroup.closure {h,t} = ⊤)
    (hh : |h|ₘ ≤ x) {k : ℕ} (ht : |t|ₘ ≤ x^k) (a : G) : ∃ n : ℕ, |a|ₘ ≤ x^n := by
  have ha : a ∈ Subgroup.closure ({h,t} : Set G) := by rw [hg]; trivial
  induction ha using Subgroup.closure_induction with
  | mem y hmem =>
    rcases Set.mem_insert_iff.mp hmem with e|e
    · exact ⟨1, by simpa [e] using hh⟩
    · rw [Set.mem_singleton_iff] at e
      exact ⟨k, e.symm ▸ ht⟩
  | one => exact ⟨0, by simp⟩
  | inv y _ ih => simpa only [mabs_inv] using ih
  | mul y z _ _ hy hz =>
    obtain ⟨i, yi⟩ := hy
    obtain ⟨j, zj⟩ := hz
    refine ⟨i+j, mabs_le'.mpr ⟨?_,?_⟩⟩
    · rw [pow_add]
      exact mul_le_mul' (le_trans (le_mabs_self _) yi) (le_trans (le_mabs_self _) zj)
    · rw [mul_inv_rev, add_comm, pow_add]
      exact mul_le_mul' (le_trans (inv_le_mabs _) zj) (le_trans (inv_le_mabs _) yi)

theorem dominance {h t T : G} (hne : h ≠ 1) (hg : Subgroup.closure {h,t} = ⊤)
    (grow : let s := t*h*t⁻¹
            let v := doubleConj s h
            T*v*T⁻¹ = doubleConj s v * v) (k : ℕ) : |h|ₘ ^ k < |t|ₘ := by
  let s := t*h*t⁻¹
  let v := doubleConj s h
  let x := |v|ₘ
  have hle : |h|ₘ ≤ x := dominates_factor s h
  have hx : 1 < x := (one_lt_mabs.mpr hne).trans_le hle
  have e : x ^ 2 < T * x * T⁻¹ := expander s T v hx grow
  by_contra! ht
  obtain ⟨j, hj⟩ := bound_from_generators hg hle (ht.trans (pow_le_pow_left' hle k)) T
  let N := j+j+1
  have hlt := pow_lt_pow_left' (show N ≠ 0 by omega) e
  rw [conj_pow, ← pow_mul] at hlt
  have hupper : T * x ^ N * T⁻¹ ≤ x ^ (j+N+j) := by
    rw [pow_add x (j+N) j, pow_add x j N]
    exact mul_le_mul' (mul_le_mul' ((le_mabs_self _).trans hj) le_rfl) ((inv_le_mabs _).trans hj)
  exact (not_lt.mpr (pow_le_pow_right' hx.le (by omega : j+N+j ≤ 2*N))) (hlt.trans_le hupper)
end K1618

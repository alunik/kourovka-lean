import Cut.Statement
namespace Cut
variable {H : Type*} [Group H]
def Good (x : H) : Prop := x ^ 18 = 1 ∧ IsConj x (x ^ 13)

theorem good9 {x : H} (o : x ^ 9 = 1) (c : IsConj x (x ^ 4)) : Good x := by
  constructor
  · rw [show 18 = 9+9 by rfl, pow_add, o, one_mul]
  · rw [show 13 = 9+4 by rfl, pow_add, o, one_mul]
    exact c

theorem good_conj {x y : H} (h : IsConj x y) (hy : Good y) : Good x := by
  refine ⟨?_, h.trans (hy.2.trans (h.symm.pow 13))⟩
  have h' := h.pow 18
  rw [hy.1] at h'
  obtain ⟨a, ha⟩ := isConj_iff.mp h'.symm
  simpa using ha.symm

theorem good_inv {x : H} (hy : Good x⁻¹) : Good x := by
  constructor
  · simpa [inv_pow] using hy.1
  · obtain ⟨a, ha⟩ := isConj_iff.mp hy.2
    exact isConj_iff.mpr ⟨a, by simpa [inv_pow,mul_assoc] using congrArg Inv.inv ha⟩

theorem conj_of_intertwine {x y c : H} (h : c*x = y*c) : IsConj x y :=
  isConj_iff.mpr ⟨c, by rw [h, mul_assoc, mul_inv_cancel, mul_one]⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem residues : ∀ d : Fin 19, ∀ k : Fin 18, d.val ∣ 18 →
    d.val / Nat.gcd d.val k.val = d.val →
    k.val % d.val = 1 % d.val ∨ k.val % d.val = 13 % d.val ∨
    k.val % d.val = 7 % d.val ∨ (k.val+1) % d.val = 0 ∨
    (k.val+13) % d.val = 0 ∨ (k.val+7) % d.val = 0 := by decide

theorem cut_of_good [Finite H] (h : ∀ x : H, Good x) : IsCut H := by
  intro x y hxy
  obtain ⟨o,c⟩ := h x
  have c7 : IsConj x (x^7) := by
    have t := c.trans (c.pow 13)
    rw [← pow_mul, pow_eq_pow_mod _ o] at t
    exact t
  have he : orderOf y = orderOf x := by rw [← Nat.card_zpowers, ← Nat.card_zpowers, hxy]
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (hxy.symm ▸ Subgroup.mem_zpowers y : y ∈ Subgroup.zpowers x)
  have hm' : x ^ (m % 18).toNat = y := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (18:ℤ) ≠ 0)),
      ← zpow_eq_zpow_emod m (by simpa using o : x ^ (18:ℤ) = 1), hm]
  let k := (m % 18).toNat
  have hk : k < 18 := by dsimp [k]; omega
  have hh : x ^ k = y := hm'
  rw [← hh, orderOf_pow] at he
  have hd := orderOf_dvd_of_pow_eq_one o
  have hd' := Nat.le_of_dvd (by decide : 0 < 18) hd
  have pos := orderOf_pos x
  have fwd {i : ℕ} (ci : IsConj x (x^i)) (e : k % orderOf x = i % orderOf x) : IsConj x y :=
    by rw [← hh, pow_inj_mod.mpr e]; exact ci
  have rev {i : ℕ} (ci : IsConj x (x^i)) (e : (k+i) % orderOf x = 0) : IsConj x y⁻¹ := by
    have hmul : y * x^i = 1 := by
      rw [← hh, ← pow_add, ← pow_mod_orderOf, e, pow_zero]
    rw [inv_eq_iff_mul_eq_one.mpr hmul]
    exact ci
  have c1 : IsConj x (x^1) := by rw [pow_one]
  rcases residues ⟨orderOf x,by omega⟩ ⟨k,hk⟩ hd he with e|e|e|e|e|e
  · exact .inl (fwd c1 e)
  · exact .inl (fwd c e)
  · exact .inl (fwd c7 e)
  · exact .inr (rev c1 e)
  · exact .inr (rev c e)
  · exact .inr (rev c7 e)
end Cut

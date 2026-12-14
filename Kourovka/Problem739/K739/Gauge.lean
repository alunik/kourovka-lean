import K739.Defs
noncomputable section
open Equiv
namespace K739
variable {p : ℕ} [Fact p.Prime]
private def pot (y : V (Pt p)) : V (Pt p)
  | (none, _) => 0
  | (some _, none) => -y (none, some 0)
  | (some x, some v) => -y (none, negRecip (some (v - x)))

theorem gauge_exists (y : V (Pt p)) :
    ∃ z : V (Pt p), act (A p) z = z ∧ ∀ u, (z - act (B p) z) (none,u) = y (none,u) := by
  refine ⟨pot y, ?_, ?_⟩
  · funext ⟨x,v⟩
    change pot y (x.map (· - 1), v.map (· - 1)) = pot y (x,v)
    cases x <;> cases v <;> simp [pot]
  · intro u
    change 0 - pot y (some 0, negRecip u) = _
    suffices ∀ v : Pt p, 0 - pot y (some 0, v) = y (none, negRecip v) by
      rw [this, negRecip_inv]
    intro v
    cases v <;> simp [pot, negRecip]

private theorem move {z : V (Pt p)} (hz : act (A p) z = z)
    (u x : Pt p) (d : ZMod p) : z (u.map (· - d), x.map (· - d)) = z (u,x) := by
  suffices ∀ n : ℕ, z (u.map (· - (n : ZMod p)), x.map (· - (n : ZMod p))) = z (u,x) by
    simpa using this d.val
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrFun hz (u.map (· - (n : ZMod p)), x.map (· - (n : ZMod p)))
    refine Eq.trans ?_ (h.trans ih)
    cases u <;> cases x <;> simp [act, push, A, shift, sub_add_eq_sub_sub]

theorem gauge_unique (z : V (Pt p)) (ha : act (A p) z = z)
    (hb : ∀ u, (z - act (B p) z) (none, u) = 0) : z - act (B p) z = 0 := by
  have e (u : Pt p) : z (none,u) = z (some 0, negRecip u) := sub_eq_zero.mp (hb u)
  have f (x u : Pt p) : z (x,u) = if x = u then z (none,none) else z (none,some 0) := by
    have base (v : ZMod p) : z (none,some v) = z (none,some 0) := by
      simpa using (move ha none (some v) v).symm
    cases x with
    | none => cases u <;> simp [base]
    | some x =>
      rw [← move ha (some x) u x]
      simp only [Option.map_some, sub_self]
      have E (v : Pt p) : z (some 0,v) = z (none,negRecip v) := by
        rw [e, negRecip_inv]
      rw [E]
      cases u with
      | none => simp [negRecip]
      | some v =>
        by_cases he : x = v
        · subst v; simp [negRecip]
        · simp [negRecip, sub_ne_zero.mpr (Ne.symm he), base, he]
  funext ⟨x,u⟩
  change z (x,u) - z ((B p)⁻¹ x,(B p)⁻¹ u) = 0
  rw [f x u, f ((B p)⁻¹ x) ((B p)⁻¹ u)]
  simp only [Equiv.apply_eq_iff_eq, sub_self]

variable {G X : Type} [Group G] {q : G →* Perm X} {c : G → V X}
theorem gauge_adjust (h : Cross q c) (z : V X) :
    Cross q (fun g => c g - (z - act (q g) z)) := by
  intro g k
  dsimp only
  rw [h, map_mul, act_mul, act_sub, act_sub]
  abel

theorem norm_generator (h : Cross q c) (a : G) {n : ℕ} (hn : 0 < n) (ha : a ^ n = 1) :
    ∃ z : V X, c a = z - act (q a) z := by
  let S := ∑ i ∈ Finset.range n, c (a^i)
  have hS : (n : ℚ) • c a + act (q a) S = S := by
    have hs : (∑ i ∈ Finset.range n, c (a^(i+1))) = S := by
      have hh := Finset.sum_range_succ' (fun i => c (a^i)) n
      rw [Finset.sum_range_succ, ha, pow_zero] at hh
      exact (add_right_cancel hh).symm
    simp_rw [pow_succ', h a, Finset.sum_add_distrib] at hs
    rw [Finset.sum_const, Finset.card_range] at hs
    rw [Nat.cast_smul_eq_nsmul]
    refine Eq.trans ?_ hs
    congr 1
    funext i
    simp [act, S]
  refine ⟨(n : ℚ)⁻¹ • S, ?_⟩
  have E : (n : ℚ) • c a = S - act (q a) S := eq_sub_of_add_eq hS
  rw [← inv_smul_smul₀ (show (n : ℚ) ≠ 0 by positivity) (c a), E, smul_sub]
  rfl
end K739

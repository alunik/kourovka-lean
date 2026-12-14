import Mathlib

set_option autoImplicit false

namespace K1223

namespace Blocks

/-- The value read off at the origin after the product acts, before reducing modulo a block. -/
private def score {k : ℕ} (f : Fin k → ℕ) : ℕ :=
  ∑ i, (k - 1 - i.val) * f i

private theorem score_succ {k : ℕ} (f : Fin (k + 1) → ℕ) :
    score f = k * f 0 + score (fun i : Fin k => f i.succ) := by
  unfold score
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero,
    Nat.sub_sub, Nat.add_comm 1]

private theorem score_lt {k : ℕ} (hk : 0 < k) (f : Fin k → Fin k) :
    score (fun i => (f i).val) < k ^ 3 := by
  let : NeZero k := ⟨hk.ne'⟩
  calc
    _ < ∑ _i : Fin k, k * k := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (f i).isLt
    _ = k ^ 3 := by simp [pow_succ, mul_assoc]

private theorem score_add_dot {k : ℕ} (f : Fin k → ℕ) :
    score f + ∑ i, i.val * f i = (k - 1) * ∑ i, f i := by
  unfold score
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, Nat.sub_add_cancel (by omega : i.val ≤ k - 1)]

/-- Equality in the rearrangement inequality, by the sum of squared displacements. -/
private theorem score_rigid {k : ℕ} (σ : Equiv.Perm (Fin k))
    (h : score (fun i => (σ i).val) = score (fun i : Fin k => i.val)) : σ = 1 := by
  have e := score_add_dot (fun i => (σ i).val)
  rw [h, Equiv.sum_comp σ (fun i : Fin k => i.val)] at e
  have dot : (∑ i : Fin k, i.val * (σ i).val) = ∑ i : Fin k, i.val * i.val :=
    Nat.add_left_cancel (e.trans (score_add_dot (fun i : Fin k => i.val)).symm)
  have dot' : (∑ i : Fin k, (i.val : ℤ) * (σ i).val) =
      ∑ i : Fin k, (i.val : ℤ) * i.val := by exact_mod_cast dot
  have squares : (∑ i : Fin k, ((σ i).val : ℤ) ^ 2) =
      ∑ i : Fin k, (i.val : ℤ) ^ 2 := Equiv.sum_comp σ (fun i : Fin k => (i.val : ℤ) ^ 2)
  have hz : (∑ i : Fin k, ((i.val : ℤ) - (σ i).val) ^ 2) = 0 := by
    simp_rw [sub_sq, mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dot', squares]
    simp only [sq]
    ring
  apply Equiv.ext
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
    (Finset.mem_univ _)
  have hi' := sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  apply Fin.ext
  exact_mod_cast hi'.symm

private theorem scores_equal {M : Finset ℕ} {a b : ℕ}
    (ha : a < M.lcm id) (hb : b < M.lcm id)
    (h : ∀ m ∈ M, (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd : M.lcm id ∣ b - a :=
    Finset.lcm_dvd fun m hm => ((ZMod.natCast_eq_natCast_iff a b m).mp (h m hm)).dvd'
  have hd' : M.lcm id ∣ a - b :=
    Finset.lcm_dvd fun m hm => ((ZMod.natCast_eq_natCast_iff a b m).mp (h m hm)).symm.dvd'
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  have := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
  omega

private abbrev Point (M : Finset ℕ) := Σ m : M, ZMod m.val × ZMod m.val

private def shear (m i : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.1 + 1, p.2 + p.1 * i)
  invFun p := (p.1 - 1, p.2 - (p.1 - 1) * i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private noncomputable def letter {M : Finset ℕ} {n : ℕ} (e : Point M ↪ Fin n) (i : ℕ) :
    Equiv.Perm (Fin n) :=
  (Equiv.Perm.sigmaCongrRight (fun m : M => shear m.val i)).viaEmbedding e

private theorem letter_apply {M : Finset ℕ} {n : ℕ} (e : Point M ↪ Fin n) (i : ℕ)
    (m : M) (u v : ZMod m.val) :
    letter e i (e ⟨m, u, v⟩) = e ⟨m, u + 1, v + u * i⟩ := by
  unfold letter
  rw [Equiv.Perm.viaEmbedding_apply]
  rfl

private theorem read_score {M : Finset ℕ} {n k : ℕ} (e : Point M ↪ Fin n) (m : M)
    (f : Fin k → ℕ) :
    (List.ofFn (fun i => letter e (f i))).prod (e ⟨m, 0, 0⟩) =
      e ⟨m, (k : ZMod m.val), (score f : ZMod m.val)⟩ := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun i : Fin k => f i.succ), letter_apply, score_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_succ, add_comm]

private theorem embedding (n : ℕ) (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (hn : (∑ m ∈ M, m ^ 2) ≤ n) : Nonempty (Point M ↪ Fin n) := by
  let : ∀ m : M, NeZero m.val := fun m => ⟨(hM m.val m.property).ne'⟩
  apply Function.Embedding.nonempty_of_card_le
  simp only [Point, Fintype.card_sigma, Fintype.card_prod, ZMod.card, Fintype.card_fin,
    Finset.univ_eq_attach]
  simpa only [sq, Finset.sum_attach M (fun m : ℕ => m * m)] using hn

end Blocks

open Blocks in
theorem block_rigid (n : ℕ) (M : Finset ℕ) (k : ℕ) (hM : ∀ m ∈ M, 0 < m) (hk : 0 < k)
    (hn : (∑ m ∈ M, m ^ 2) ≤ n) (hl : k ^ 3 ≤ M.lcm id) :
    ∃ x : Fin k → Equiv.Perm (Fin n), ∀ σ : Equiv.Perm (Fin k),
      (List.ofFn (fun i => x (σ i))).prod = (List.ofFn x).prod → σ = 1 := by
  obtain ⟨e⟩ := embedding n M hM hn
  refine ⟨fun i => letter e i.val, ?_⟩
  intro σ hσ
  apply score_rigid
  apply scores_equal ((score_lt hk σ).trans_le hl) ((score_lt hk id).trans_le hl)
  intro m hm
  let b : M := ⟨m, hm⟩
  have hp := DFunLike.congr_fun hσ (e ⟨b, 0, 0⟩)
  rw [read_score e b (fun i => (σ i).val), read_score e b (fun i : Fin k => i.val)] at hp
  have hpair := sigma_mk_injective (β := fun t : M => ZMod t.val × ZMod t.val)
    (i := b) (e.injective hp)
  exact congrArg Prod.snd hpair

end K1223

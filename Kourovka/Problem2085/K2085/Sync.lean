import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import K2085.SyncLin
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
noncomputable section
open Finset
namespace K2085
namespace Sync
variable {P : ℕ}

theorem generated [NeZero P] (s : ℤ) (h : s ∣ (P:ℤ) - 1) (y : ZMod P) :
    ∃ k : ℕ, k < P ∧ y = k • (s : ZMod P) := by
  obtain ⟨q,hq⟩ := h
  have h' := congrArg (fun z : ℤ => (z : ZMod P)) hq
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, Int.cast_one, Int.cast_mul,
    zero_sub] at h'
  let k := -y * (q : ZMod P)
  refine ⟨k.val, k.val_lt, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  dsimp [k]
  rw [mul_assoc, mul_comm (q : ZMod P), ← h']
  simp

theorem approx (s D P M T t r x : ℤ) (hp : 0 < P) (_hm : 0 < M) (hd : 0 < D)
    (ht : 0 ≤ t) (ht' : t < P)
    (hbig : P * (D+1) < M * |s|) (hr : r = s*T / (P*D))
    (hx : t + D*r*P = s*x) : |x-T| < M := by
  have hpd : 0 < P*D := by positivity
  have h1 := Int.emod_nonneg (s*T) hpd.ne'
  have h2 := Int.emod_lt_of_pos (s*T) hpd
  have h3 := Int.emod_add_mul_ediv (s*T) (P*D)
  rw [← hr] at h3
  have he : (x - T)*s = t - s*T % (P*D) := by
    linear_combination h3 - hx
  have h4 : |(x-T)*s| < M*|s| := by
    rw [he, abs_lt]; constructor <;> nlinarith
  rw [abs_mul] at h4
  exact lt_of_mul_lt_mul_right h4 (abs_nonneg s)

theorem schedule (s D t : ℤ) (M l : ℕ) (hp : 0 < P) (hm : 0 < M) (hd : 0 < D)
    (ht : 0 ≤ t) (ht' : t < P) (hbig : (P:ℤ)*(D+1) < (M:ℤ)*|s|)
    (hs : s ∣ (P:ℤ) - 1) (d : ℕ)
    (hc : t ≡ D * -(s*((l:ℤ)+M+d) / ((P:ℤ)*D)) [ZMOD s]) :
    ∃ k : ℕ, l ≤ k ∧ k < l + 2*M ∧
      (t : ZMod P) = (d:ZMod P)*s + k • (s:ZMod P) := by
  let T := (l:ℤ) + M + d
  let r := s*T / ((P:ℤ)*D)
  have h1 : t ≡ -(D*r) [ZMOD s] := by rw [← mul_neg]; exact hc
  have h2 : (P:ℤ) ≡ 1 [ZMOD s] := Int.modEq_iff_dvd.mpr hs |>.symm
  have hv : t + D*r*(P:ℤ) ≡ 0 [ZMOD s] := by
    simpa using h1.add (h2.mul_left (D*r))
  obtain ⟨x,hx⟩ := Int.modEq_zero_iff_dvd.mp hv
  have hx' := approx s D P M T t r x (by exact_mod_cast hp) (by exact_mod_cast hm)
    hd ht ht' hbig rfl hx
  rw [abs_lt] at hx'
  dsimp only [T] at hx'
  let k := (x - d).toNat
  have hk : (k:ℤ) + d = x := by dsimp [k]; omega
  refine ⟨k, by omega, by omega, ?_⟩
  rw [← hk] at hx
  have he := congrArg (fun z : ℤ => (z : ZMod P)) hx
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero] at he
  rw [he, nsmul_eq_mul]
  ring

variable {I : Type} [Fintype I]
theorem realize (s : I → ℤ) (N : ℕ) (D : ℤ) (hd : 0 < D)
    (hbig : ∀ i, (D+1)*(2*(N:ℤ)+1) < |s i|)
    (hcrt : ∀ r : I → ℤ, ∃ t : ℤ, ∀ i, t ≡ D * r i [ZMOD s i]) :
    ∃ (P B : ℕ) (_ : NeZero P), 0 < B ∧ N * B ≤ P ∧
      (∀ a : I, ∀ y : ZMod P, ∃ k : ℕ, k < P ∧ y = k • (s a : ZMod P)) ∧
      ∀ i : Fin N, ∀ δ : I → ZMod P, ∃ t : ZMod P, ∀ a : I, ∃ k : ℕ,
      i.val*B ≤ k ∧ k < (i.val+1)*B ∧ t = δ a + k • (s a : ZMod P) := by
  let M : ℕ := ∏ a, (s a).natAbs
  let P := N * (2*M) + 1
  have hp : 0 < P := Nat.succ_pos _
  have hm : 0 < M := by
    apply prod_pos
    intro i _
    have hi := hbig i
    have : 0 < (D+1)*(2*(N:ℤ)+1) := by positivity
    exact Int.natAbs_pos.mpr (abs_pos.mp (this.trans hi))
  have hdiv : ∀ i, s i ∣ (M:ℤ) := by
    intro i
    have h : (s i).natAbs ∣ M := dvd_prod_of_mem _ (mem_univ i)
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
  have hps : ∀ i, s i ∣ (P:ℤ) - 1 := by
    intro i
    dsimp [P]
    rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hdiv i) _) _
  let _ : NeZero P := ⟨hp.ne'⟩
  refine ⟨P,2*M,inferInstance,by omega,by dsimp [P]; omega,fun a => generated _ (hps a),?_⟩
  intro i δ
  choose d _ hd' using fun a => generated (s a) (hps a) (δ a)
  let l := i.val*(2*M)
  let r := fun a => -(s a*((l:ℤ)+M+d a) / ((P:ℤ)*D))
  obtain ⟨t,ht⟩ := hcrt r
  let v := t % (M:ℤ)
  have hv : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have hv' : v < (M:ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨v, fun a => ?_⟩
  have hvp : v < (P:ℤ) := by
    have hn : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt)
    have hle := le_mul_of_one_le_left (Nat.zero_le (2*M)) hn
    exact hv'.trans_le (by exact_mod_cast (show M ≤ P by unfold P; omega))
  have hsize : (P:ℤ)*(D+1) < (M:ℤ)*|s a| := by
    have h := mul_lt_mul_of_pos_left (hbig a) (show 0 < (M:ℤ) by omega)
    have h1 : 1 ≤ (M:ℤ) := by omega
    dsimp [P]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ D+1 by omega)]
  have hc := ((Int.mod_modEq t M).of_dvd (hdiv a)).trans (ht a)
  rw [add_mul,one_mul,hd' a,nsmul_eq_mul]
  exact schedule (s a) D v M l hp hm hd hv hvp hsize (hps a) (d a) hc

end Sync

open Sync in
theorem exists_sync {E I : Type} [Fintype E] [Fintype I] (L : I → E → ℤ)
    (hL : ∀ a : I, ∃ e, L a e ≠ 0)
    (hsep : ∀ a b : I, a ≠ b → ∃ e, L a e ≠ 0 ∧ L b e = 0) (N : ℕ) :
    ∃ (P B : ℕ) (_ : NeZero P) (z : E → ZMod P), 0 < B ∧ N * B ≤ P ∧
    (∀ a : I, ∀ y : ZMod P, ∃ k : ℕ, k < P ∧ y = k • (∑ e, L a e • z e)) ∧
    ∀ i : Fin N, ∀ δ : I → ZMod P, ∃ t : ZMod P, ∀ a : I, ∃ k : ℕ,
    i.val * B ≤ k ∧ k < (i.val + 1) * B ∧ t = δ a + k • (∑ e, L a e • z e) := by
  classical
  obtain ⟨u,v,hu,hv⟩ := directions L hL hsep
  obtain ⟨T,D,hD,hsize,hcrt⟩ :=
    arrange (fun i => dot (L i) u) (fun i => dot (L i) v) hu hv N
  let s := fun i => T * dot (L i) u + dot (L i) v
  obtain ⟨P,B,hP,hB,hNB,hgen,hsch⟩ := realize s N D hD hsize hcrt
  let z : E → ZMod P := fun e => ↑(T * u e + v e)
  have hz (a : I) : (∑ e, L a e • z e) = (s a : ZMod P) := by
    simp only [s, dot, z, Int.cast_add, Int.cast_mul, Int.cast_sum, zsmul_eq_mul,
      mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    ring
  refine ⟨P,B,hP,z,hB,hNB,?_⟩
  simp_rw [hz]
  exact ⟨hgen,hsch⟩

end K2085

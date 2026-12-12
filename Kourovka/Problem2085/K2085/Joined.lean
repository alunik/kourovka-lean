import K2085.Orbit

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085

namespace JoinedProof

variable {α V : Type} {w : Word α} (Y : Window w V)

theorem live_pow (s : V × Phase w) (n : ℕ) :
    Y.live ((adv w Y.p ^ n) s) ↔ Y.live s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Y.stable, ih]

variable (i : Phase w) (hi : i.val = 0)

include hi in
theorem from_zero (v : V) (j : Phase w) :
    Y.live (act Y.p v (pre w j)⁻¹,i) ↔ Y.live (v,j) := by
  rw [← live_pow Y _ j.val, adv_prefix w Y.p _ i hi, ← act_mul, inv_mul_cancel, act_one]

include hi in
theorem full_laps (v : V) (n : ℕ) :
    (adv w Y.p ^ (n * w.length)) (v,i) = (act Y.p v ((FreeGroup.mk w)^n),i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply, ih,
      adv_lap w Y.p _ i hi, pow_succ, act_mul]

include hi in
theorem prefix_laps (v : V) (n : ℕ) (j : Phase w) :
    (adv w Y.p ^ (n * w.length + j.val)) (v,i) =
      (act Y.p v ((FreeGroup.mk w)^n * pre w j),j) := by
  rw [add_comm, pow_add, Equiv.Perm.mul_apply, full_laps Y i hi,
      adv_prefix w Y.p _ i hi, act_mul]

include hi in
theorem retained_iff (hy : Joined w V Y) {o : V} (ho : Y.live (o,i)) (y : V) (j : Phase w) :
    Retained w Y.p o y j ↔ Y.live (y,j) := by
  constructor
  · rintro ⟨n,rfl⟩
    rw [← prefix_laps Y i hi, live_pow]
    exact ho
  · intro h
    obtain ⟨n,hn⟩ := hy _ _ ho h
    let k : Phase w := ⟨n % w.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩
    rw [← Nat.div_add_mod' n w.length] at hn
    change (adv w Y.p ^ (n / w.length * w.length + k.val)) (o,i) = (y,j) at hn
    rw [prefix_laps Y i hi] at hn
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hn
    exact ⟨n / w.length, h₂ ▸ h₁⟩

def rightPerm (p : α → Equiv.Perm V) (g : FreeGroup α) : Equiv.Perm V where
  toFun v := act p v g
  invFun v := act p v g⁻¹
  left_inv v := by
    change act p (act p v g) g⁻¹ = v
    rw [← act_mul, mul_inv_cancel, act_one]
  right_inv v := by
    change act p (act p v g⁻¹) g = v
    rw [← act_mul, inv_mul_cancel, act_one]

theorem rightPerm_pow (p : α → Equiv.Perm V) (g : FreeGroup α) (n : ℕ) (v : V) :
    (rightPerm p g ^ n) v = act p v (g^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ, act_mul]
    rfl

def stabilizer (p : α → Equiv.Perm V) (o : V) : Subgroup (FreeGroup α) where
  carrier := {g | act p o g = o}
  one_mem' := act_one p o
  mul_mem' := by
    intro g h hg hh
    change act p o g = o at hg
    change act p o (g * h) = o
    rw [act_mul,hg]
    exact hh
  inv_mem' := by
    intro g hg
    change act p o g = o at hg
    change act p o g⁻¹ = o
    have h := act_mul p o g g⁻¹
    rwa [mul_inv_cancel, act_one, hg, eq_comm] at h

variable [Fintype V]

theorem index_ne (p : α → Equiv.Perm V) (o : V) (ht : Transit p o)
    (n : ℕ) (hn : 0 < n) (hsmall : n < Fintype.card V) :
    (stabilizer p o).index ≠ n := by
  let H := stabilizer p o
  intro he
  have hz : H.index ≠ 0 := by rw [show H.index = n from he]; omega
  let _ : Finite (FreeGroup α ⧸ H) := H.index_ne_zero_iff_finite.mp hz
  choose g hg using ht
  let f : V → FreeGroup α ⧸ H := fun v => ((g v)⁻¹ : FreeGroup α)
  have hi : Function.Injective f := by
    intro v u h
    have hm := QuotientGroup.eq.mp h
    change act p o ((g v)⁻¹⁻¹ * (g u)⁻¹) = o at hm
    rw [inv_inv, act_mul, hg] at hm
    have e := congrArg (fun y => act p y (g u)) hm
    change act p (act p v (g u)⁻¹) (g u) = act p o (g u) at e
    rwa [← act_mul, inv_mul_cancel, act_one, hg] at e
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card, ← H.index_eq_card, show H.index = n from he] at h
  exact (not_lt_of_ge h) hsmall

def starts : Finset V := Finset.univ.filter fun v => Y.live (v,i)

@[simp] theorem mem_starts (v : V) : v ∈ starts Y i ↔ Y.live (v,i) := by
  simp [starts]

include hi in
theorem starts_cycle (hy : Joined w V Y) :
    (rightPerm Y.p (FreeGroup.mk w)).IsCycleOn (starts Y i) := by
  refine ⟨(rightPerm Y.p (FreeGroup.mk w)).bijOn (fun v => ?_),?_⟩
  · simp only [Finset.mem_coe, mem_starts]
    change Y.live (act Y.p v (FreeGroup.mk w),i) ↔ Y.live (v,i)
    rw [← adv_lap w Y.p v i hi, live_pow]
  · intro a ha b hb
    obtain ⟨n,hn⟩ := (retained_iff Y i hi hy ((mem_starts Y i a).mp ha) b i).mpr
      ((mem_starts Y i b).mp hb)
    have hv : pre w i = 1 := by unfold pre; rw [hi]; rfl
    rw [hv,mul_one] at hn
    exact ⟨n,by rw [zpow_natCast, rightPerm_pow, hn]⟩

end JoinedProof

open JoinedProof in
theorem joined_witness {α V : Type} [Fintype V] (w : Word α) (hne : w ≠ [])
    (Y : Window w V) (hy : Joined w V Y) :
    ∃ (o : V) (H : Subgroup (FreeGroup α)) (n : ℕ), Transit Y.p o ∧
      (∀ y, Good w (Retained w Y.p o y)) ∧ (∀ g, g ∈ H ↔ act Y.p o g = o) ∧
      0 < n ∧ (FreeGroup.mk w)^n ∈ H ∧
      (∀ k : ℕ, 0 < k → k < n → (FreeGroup.mk w)^k ∉ H) ∧ H.index ≠ n := by
  let i : Phase w := ⟨0, List.length_pos_iff.mpr hne⟩
  have hi : i.val = 0 := rfl
  obtain ⟨v,j,hmiss⟩ := Y.missed
  obtain ⟨u,hu⟩ := Y.outside v
  let o := act Y.p v (pre w u)⁻¹
  have ho : Y.live (o,i) := (from_zero Y i hi _ _).mpr hu
  have hmem : o ∈ starts Y i := (mem_starts Y i _).mpr ho
  have he (y) : Retained w Y.p o y = (fun j => Y.live (y,j)) :=
    funext fun j => propext (retained_iff Y i hi hy ho y j)
  have ht : Transit Y.p o := by
    intro y
    obtain ⟨k,hk⟩ := Y.outside y
    obtain ⟨m,hm⟩ := (retained_iff Y i hi hy ho y k).mpr hk
    exact ⟨_,hm⟩
  have hc := starts_cycle Y i hi hy
  have hn : 0 < (starts Y i).card := Finset.card_pos.mpr ⟨o,hmem⟩
  refine ⟨o,stabilizer Y.p o,(starts Y i).card,ht,?_,fun _ => Iff.rfl,hn,?_,?_,?_⟩
  · intro y
    rw [he]
    exact Y.good y
  · change act Y.p o ((FreeGroup.mk w)^(starts Y i).card) = o
    rw [← rightPerm_pow]
    exact hc.pow_card_apply hmem
  · intro k hk hlt h
    change act Y.p o ((FreeGroup.mk w)^k) = o at h
    rw [← rightPerm_pow] at h
    exact (not_lt_of_ge (Nat.le_of_dvd hk ((hc.pow_apply_eq hmem).mp h))) hlt
  · apply index_ne Y.p o ht _ hn
    have hm : act Y.p v (pre w j)⁻¹ ∉ starts Y i := by
      rw [mem_starts,from_zero Y i hi]
      exact hmiss
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact ⟨Finset.subset_univ _,fun h => hm (h (Finset.mem_univ _))⟩

end K2085

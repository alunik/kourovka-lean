import K2085.VoltageBase

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Voltage
variable {α V I : Type} [Fintype I] {w : Word α} {P : ℕ}
variable (R : Rich w V I) (z : α × V → ZMod P)

abbrev Lift (w : Word α) (V : Type) (P : ℕ) := (V × ZMod P) × Phase w
def up (s : V × Phase w) (h : ZMod P) : Lift w V P := ((s.1,h),s.2)
def down (s : Lift w V P) : V × Phase w := (s.1.1,s.2)
@[simp] theorem down_up (s : V × Phase w) (h : ZMod P) : down (up s h) = s := rfl

def raw (x : α) : Equiv.Perm (V × ZMod P) where
  toFun v := (R.p x v.1, v.2 + z (x,v.1))
  invFun v := ((R.p x).symm v.1, v.2 - z (x,(R.p x).symm v.1))
  left_inv := by intro v; simp
  right_inv := by intro v; simp

def inc (s : V × Phase w) : ZMod P := sign s • z (EdgeAt w R.p s)

theorem raw_step (s : V × Phase w) (h : ZMod P) :
    adv w (raw R z) (up s h) = up (adv w R.p s) (h + inc R z s) := by
  rcases s with ⟨v,j⟩
  cases hx : (rhs w j).2 <;>
    simp [adv, up, raw, step, inc, sign, EdgeAt, hx, sub_eq_add_neg]

def acc (a : I) (n : ℕ) : ZMod P :=
  ∑ d ∈ Finset.range n, inc R z (base R a d)

def walk (a : I) (n : ℕ) : Lift w V P :=
  up (base R a n) (acc R z a n)

@[simp] theorem down_walk (a : I) (n : ℕ) :
    down (walk R z a n) = base R a n := rfl

theorem walk_succ (a : I) (n : ℕ) :
    walk R z a (n+1) = adv w (raw R z) (walk R z a n) := by
  rw [walk,walk,base_succ,raw_step]
  simp [acc, Finset.sum_range_succ]

variable [Fintype V]

def shift (a : I) := acc R z a (period R a)

theorem shift_form [Fintype α] (a : I) :
    shift R z a = ∑ e, form R a e • z e := by
  unfold shift acc inc form
  simp_rw [zsmul_eq_mul, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [ite_mul]

theorem base_period (a : I) (k d : ℕ) :
    base R a (k * period R a + d) = base R a d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (adv w R.p ^ period R a) (root R a) = root R a := base_return R a
    rw [Nat.succ_mul, add_right_comm, base, pow_add, Equiv.Perm.mul_apply, h]
    exact ih

theorem acc_period (a : I) (k d : ℕ) :
    acc R z a (k * period R a + d) = acc R z a d + k • shift R z a := by
  have hz (l r : ℕ) : acc R z a (l * period R a + r) =
      acc R z a (l * period R a) + acc R z a r := by
    unfold acc
    rw [Finset.sum_range_add]
    simp_rw [base_period]
  rw [hz, add_comm]
  congr 1
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [Nat.succ_mul, hz, ih, succ_nsmul]
    rfl

theorem walk_period (a : I) (k d : ℕ) :
    walk R z a (k * period R a + d) =
      up (base R a d) (acc R z a d + k • shift R z a) := by
  rw [walk, base_period, acc_period]

theorem walk_close (a : I) :
    walk R z a (P * period R a) = walk R z a 0 := by
  simpa [walk, nsmul_eq_mul] using walk_period R z a P 0

def Covers : Prop :=
  ∀ a : I, ∀ y : ZMod P, ∃ k : ℕ, k < P ∧ y = k • shift R z a

theorem shift_inj (h : Covers R z) (a : I) {k l : ℕ} (hk : k < P) (hl : l < P)
    (he : k • shift R z a = l • shift R z a) : k = l := by
  obtain ⟨t, _, ht⟩ := h a 1
  have eq : k • (1 : ZMod P) = l • (1 : ZMod P) := by
    rw [ht, smul_comm k t, he, smul_comm]
  simp only [nsmul_eq_mul,mul_one] at eq
  simpa only [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hl] using congrArg ZMod.val eq

theorem walk_inj (h : Covers R z) {a b : I} {m n : ℕ}
    (hm : m < P * period R a) (hn : n < P * period R b)
    (he : walk R z a m = walk R z b n) : a = b ∧ m = n := by
  have hb := congrArg down he
  simp only [down_walk] at hb
  have hab := Option.some.inj ((tr_base R a m).symm.trans
    ((congrArg R.tr hb).trans (tr_base R b n)))
  subst b
  refine ⟨rfl,?_⟩
  have hp := period_pos R a
  have em : m = m / period R a * period R a + m % period R a := (Nat.div_add_mod' _ _).symm
  have en : n = n / period R a * period R a + n % period R a := (Nat.div_add_mod' _ _).symm
  rw [em,en,base_period,base_period] at hb
  have hmod := base_uniq R (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hb
  rw [em,en,walk_period,walk_period,hmod] at he
  have e := congrArg (fun s : Lift w V P => s.1.2) he
  simp only [up, add_right_inj] at e
  have hd := shift_inj R z h a ((Nat.div_lt_iff_lt_mul hp).mpr hm)
    ((Nat.div_lt_iff_lt_mul hp).mpr hn) e
  exact em.trans ((congrArg₂ (· + ·)
    (congrArg (· * period R a) hd) hmod).trans en.symm)

theorem walk_covers (h : Covers R z) {s : Lift w V P} (hs : R.live (down s)) :
    ∃ a n, n < P * period R a ∧ walk R z a n = s := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ((R.ordinary _).mp hs)
  obtain ⟨d,hd,he⟩ := base_covers R ha
  obtain ⟨k,hk,ht⟩ := h a (s.1.2 - acc R z a d)
  refine ⟨a,k * period R a + d,?_,?_⟩
  · calc
      k * period R a + d < k * period R a + period R a := by omega
      _ = (k+1) * period R a := (Nat.succ_mul _ _).symm
      _ ≤ P * period R a := Nat.mul_le_mul_right _ hk
  · rw [walk_period,he,← ht,add_comm,sub_add_cancel]
    rfl

end K2085.Voltage

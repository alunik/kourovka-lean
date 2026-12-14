import Mathlib

/-!
Finite differences for a permutation action. Degree bounds are indexed by
the number of successive differences needed to give zero, so bound zero
means the zero function and bound one means an invariant function.
-/
namespace K814.Difference
open scoped commutatorElement

variable {H X : Type} [Group H] (ρ : H →* Equiv.Perm X)

def pull (a : H) (f : X → ℚ) : X → ℚ := fun x => f (ρ a x)
def diff (a : H) (f : X → ℚ) : X → ℚ := fun x => f (ρ a x) - f x

def Bound : ℕ → (X → ℚ) → Prop
  | 0, f => f = 0
  | n+1, f => ∀ a : H, Bound n (diff ρ a f)

theorem diff_mul (a b : H) (f : X → ℚ) :
    diff ρ (a*b) f = pull ρ b (diff ρ a f) + diff ρ b f := by
  funext x
  simp only [diff, pull, map_mul, Equiv.Perm.mul_apply, Pi.add_apply]
  ring

theorem diff_inv (a : H) (f : X → ℚ) :
    diff ρ a⁻¹ f = -pull ρ a⁻¹ (diff ρ a f) := by
  funext x
  simp [diff, pull]

theorem diff_comm (a b : H) (f : X → ℚ) :
    diff ρ ⁅a,b⁆ f = pull ρ (a⁻¹*b⁻¹)
      (diff ρ b (diff ρ a f) - diff ρ a (diff ρ b f)) := by
  funext x
  simp [diff, pull, commutatorElement_def]
  ring

theorem zero (k : ℕ) : Bound ρ k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    intro a
    rw [show diff ρ a 0 = 0 by funext x; simp [diff]]
    exact ih

theorem const (c : ℚ) : Bound ρ 1 (fun _ => c) := by
  intro a
  change diff ρ a (fun _ => c) = 0
  funext x
  simp [diff]

variable {ρ} {k m : ℕ} {f g : X → ℚ}

theorem Bound.succ (hf : Bound ρ k f) : Bound ρ (k+1) f := by
  induction k generalizing f with
  | zero =>
    change f = 0 at hf
    rw [hf]
    exact zero _ _
  | succ k ih => exact fun a => ih (hf a)

theorem Bound.mono (hf : Bound ρ k f) (h : k ≤ m) : Bound ρ m f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem Bound.add (hf : Bound ρ k f) (hg : Bound ρ k g) : Bound ρ k (f+g) := by
  induction k generalizing f g with
  | zero => simp [Bound] at hf hg ⊢; simp [hf, hg]
  | succ k ih =>
    intro a
    rw [show diff ρ a (f+g) = diff ρ a f + diff ρ a g by
      funext x; simp only [Pi.add_apply, diff]; ring]
    exact ih (hf a) (hg a)

theorem Bound.neg (hf : Bound ρ k f) : Bound ρ k (-f) := by
  induction k generalizing f with
  | zero => simp [Bound] at hf ⊢; simp [hf]
  | succ k ih =>
    intro a
    rw [show diff ρ a (-f) = -diff ρ a f by funext x; simp [diff, sub_eq_add_neg, add_comm]]
    exact ih (hf a)

theorem Bound.sub (hf : Bound ρ k f) (hg : Bound ρ k g) : Bound ρ k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Bound.lower (hf : Bound ρ k f) (a : H) : Bound ρ (k-1) (diff ρ a f) := by
  cases k with
  | zero =>
    change f = 0 at hf
    rw [hf, show diff ρ a 0 = 0 by funext x; simp [diff]]
    exact zero _ _
  | succ k => exact hf a

theorem Bound.translate (hf : Bound ρ k f) (a : H) : Bound ρ k (pull ρ a f) := by
  rw [show pull ρ a f = diff ρ a f + f by funext x; simp [pull, diff]]
  exact ((hf.lower a).mono (Nat.sub_le _ _)).add hf

/-- Discrete Leibniz rule. -/
theorem Bound.mul (hf : Bound ρ k f) (hg : Bound ρ m g) : Bound ρ (k+m) (f*g) := by
  induction k generalizing m f g with
  | zero =>
    change f = 0 at hf
    rw [hf, zero_mul]
    exact zero _ _
  | succ k ih =>
    induction m generalizing g with
    | zero =>
      change g = 0 at hg
      rw [hg, mul_zero]
      exact zero _ _
    | succ m jh =>
      intro a
      rw [show diff ρ a (f*g) = diff ρ a f * pull ρ a g + f * diff ρ a g by
        funext x; simp only [Pi.mul_apply, Pi.add_apply, pull, diff]; ring]
      have left := ih (hf a) (hg.translate a)
      rw [show k + (m+1) = k+1+m by omega] at left
      exact left.add (jh (hg a))

variable (ρ)

/-- Bounds on the first differences need only be tested on generators. -/
theorem from_generators (S : Set H) (gen : Subgroup.closure S = ⊤)
    (h : ∀ a ∈ S, Bound ρ k (diff ρ a f)) : Bound ρ (k+1) f := by
  let D : Subgroup H := {
    carrier := {a | Bound ρ k (diff ρ a f)}
    one_mem' := by
      change Bound ρ k (diff ρ 1 f)
      rw [show diff ρ 1 f = 0 by funext x; simp [diff]]
      exact zero _ _
    mul_mem' := by
      intro a b ha hb
      change Bound ρ k (diff ρ (a*b) f)
      rw [diff_mul]
      exact (Bound.translate ha b).add hb
    inv_mem' := by
      intro a ha
      change Bound ρ k (diff ρ a⁻¹ f)
      rw [diff_inv]
      exact (Bound.translate ha a⁻¹).neg }
  have le : Subgroup.closure S ≤ D := (Subgroup.closure_le _).mpr fun _ ha => h _ ha
  rw [gen] at le
  exact fun a => le (Subgroup.mem_top a)

/-- Elements whose differences lower all bounds by at least i. -/
def lowers (i : ℕ) : Subgroup H where
  carrier := {a | ∀ (k : ℕ) (f : X → ℚ), Bound ρ k f → Bound ρ (k-i) (diff ρ a f)}
  one_mem' := by
    intro k f _
    rw [show diff ρ 1 f = 0 by funext x; simp [diff]]
    exact zero _ _
  mul_mem' := by
    intro a b ha hb k f hf
    rw [diff_mul]
    exact ((ha k f hf).translate b).add (hb k f hf)
  inv_mem' := by
    intro a ha k f hf
    rw [diff_inv]
    exact ((ha k f hf).translate a⁻¹).neg

theorem lower_central (j : ℕ) :
    (⊤ : Subgroup H).lowerCentralSeries j ≤ lowers ρ (j+1) := by
  induction j with
  | zero => exact fun a _ _ _ hf => hf.lower a
  | succ j ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a ha b _ k f hf
    rw [diff_comm]
    have hp := (ih ha k f hf).lower b
    have hq := ih ha (k-1) _ (hf.lower b)
    rw [show k - (j+1) - 1 = k - (j+1+1) by omega] at hp
    rw [show k - 1 - (j+1) = k - (j+1+1) by omega] at hq
    exact (hp.sub hq).translate _

theorem fixed {a : H} (ha : a ∈ (⊤ : Subgroup H).lowerCentralSeries k)
    (hf : Bound ρ k f) (x : X) : f (ρ a x) = f x := by
  have he := lower_central ρ k ha k f hf
  rw [show k - (k+1) = 0 by omega] at he
  exact sub_eq_zero.mp (congrFun (show diff ρ a f = 0 from he) x)

/-- A finite-order element fixes every function of bounded degree. -/
theorem fixed_of_pow {a : H} {m : ℕ} (hm : 0 < m) (ha : a^m = 1)
    (hf : Bound ρ k f) (x : X) : f (ρ a x) = f x := by
  induction k generalizing f x with
  | zero =>
    change f = 0 at hf
    rw [hf]
    rfl
  | succ k ih =>
    have hd (y : X) : diff ρ a f (ρ a y) = diff ρ a f y := ih (hf a) y
    have iter (r : ℕ) (y : X) : f (ρ (a^r) y) = f y + (r : ℚ) * diff ρ a f y := by
      induction r generalizing y with
      | zero => simp
      | succ r jh =>
        rw [pow_succ, map_mul, Equiv.Perm.mul_apply, jh, hd, Nat.cast_succ]
        unfold diff
        ring
    have he := iter m x
    rw [ha, map_one, Equiv.Perm.one_apply] at he
    have hz : (m : ℚ) * diff ρ a f x = 0 := by
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hm.ne'))

end K814.Difference

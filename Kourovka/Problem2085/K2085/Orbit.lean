import Mathlib.Data.List.TakeDrop
import K2085.Basic

set_option autoImplicit false
noncomputable section
namespace K2085
variable {α V : Type}

theorem step_act (p : α → Equiv.Perm V) (v : V) (a : Letter α) :
    step p a v = act p v (FreeGroup.mk [a]) := by
  rcases a with ⟨a,_|_⟩
  · exact (act_of_inv p v a).symm
  · exact (act_of p v a).symm

theorem next_value (w : Word α) (i : Phase w) :
    (nxt w i).val = if i.val + 1 = w.length then 0 else i.val + 1 := by
  suffices ∀ (n : ℕ) (i : Fin n),
      (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 from this _ i
  rintro (_|n) i
  · exact Fin.elim0 i
  · rw [coe_finRotate]; simp [Fin.ext_iff]

theorem pre_step (w : Word α) (i : Phase w) :
    pre w i * FreeGroup.mk [rhs w i] =
      (if (nxt w i).val = 0 then FreeGroup.mk w else 1) * pre w (nxt w i) := by
  have h : w.take i.val ++ [rhs w i] = w.take (i.val+1) := by
    exact List.take_concat_get' w i.val i.isLt
  unfold pre
  rw [FreeGroup.mul_mk, h, next_value]
  split
  · rename_i he
    rw [he, List.take_length]
    simp [show FreeGroup.mk ([] : Word α) = 1 from rfl]
  · simp

theorem adv_prefix (w : Word α) (p : α → Equiv.Perm V) (v : V)
    (i : Phase w) (hi : i.val = 0) (j : Phase w) :
    (adv w p ^ j.val) (v,i) = (act p v (pre w j), j) := by
  rcases j with ⟨j,hj⟩
  induction j with
  | zero =>
    have he : (⟨0,hj⟩ : Phase w) = i := Fin.ext hi.symm
    change ((adv w p) ^ 0) (v,i) = (act p v 1, ⟨0,hj⟩)
    rw [he, act_one, pow_zero]; rfl
  | succ j ih =>
    let k : Phase w := ⟨j, by omega⟩
    have he : nxt w k = ⟨j+1,hj⟩ := by
      apply Fin.ext
      simp [next_value, k, Nat.ne_of_lt hj]
    have hs := pre_step w k
    rw [he, ite_eq_right (Nat.succ_ne_zero _), one_mul] at hs
    change ((adv w p) ^ (j+1)) (v,i) = _
    rw [pow_succ', Equiv.Perm.mul_apply, ih k.isLt]
    change (step p (rhs w k) (act p v (pre w k)), nxt w k) = _
    rw [step_act, ← act_mul, hs, he]

theorem adv_lap (w : Word α) (p : α → Equiv.Perm V) (v : V)
    (i : Phase w) (hi : i.val = 0) :
    (adv w p ^ w.length) (v,i) = (act p v (FreeGroup.mk w), i) := by
  have hi' := i.isLt
  let k : Phase w := ⟨w.length - 1, by omega⟩
  have hk : k.val + 1 = w.length := by dsimp [k]; omega
  have he : nxt w k = i := by apply Fin.ext; simp [next_value, hk, hi]
  have hs := pre_step w k
  have hp : pre w i = 1 := by unfold pre; rw [hi]; rfl
  rw [he, ite_eq_left hi, hp, mul_one] at hs
  rw [← hk, pow_succ', Equiv.Perm.mul_apply, adv_prefix w p v i hi k]
  change (step p (rhs w k) (act p v (pre w k)), nxt w k) = _
  rw [step_act, ← act_mul, hs, he]

end K2085

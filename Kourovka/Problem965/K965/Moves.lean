import K965.Node

/-! The two Hanoi moves and their first-level sections. -/
namespace K965

/- Apply the root transposition at the first letter it moves. -/
private def move (s : Equiv.Perm I) : List I → List I
  | [] => []
  | i :: w => if s i = i then i :: move s w else s i :: w

private theorem move_invol (s : Equiv.Perm I) (hs : ∀ i, s (s i) = i) :
    Function.Involutive (move s) := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : s i = i
    · rw [move, ite_eq_left hi, move, ite_eq_left hi, ih]
    · have h : s (s i) ≠ s i := fun e => hi (s.injective e)
      rw [move, ite_eq_right hi, move, ite_eq_right h, hs]

private def hanoi (x y : I) : P :=
  Function.Involutive.toPerm (move (Equiv.swap x y))
    (move_invol _ (Equiv.swap_apply_self x y))

def a : P := hanoi 1 2
def b : P := hanoi 0 2

theorem a_sq : a * a = 1 :=
  Equiv.ext fun w => move_invol (Equiv.swap 1 2) (Equiv.swap_apply_self 1 2) w

theorem b_sq : b * b = 1 :=
  Equiv.ext fun w => move_invol (Equiv.swap 0 2) (Equiv.swap_apply_self 0 2) w

private theorem a_node : a = node (Equiv.swap 1 2) (fun i => if i = 0 then a else 1) := by
  apply Equiv.ext
  intro w
  cases w with
  | nil => rfl
  | cons i w => fin_cases i <;> rfl

private theorem b_node : b = node (Equiv.swap 0 2) (fun i => if i = 1 then b else 1) := by
  apply Equiv.ext
  intro w
  cases w with
  | nil => rfl
  | cons i w => fin_cases i <;> rfl

theorem a_step : a ∈ grow ({1, a} : Set P) := by
  refine ⟨_, _, ?_, a_node⟩
  intro i
  split <;> simp

theorem b_step : b ∈ grow ({1, b} : Set P) := by
  refine ⟨_, _, ?_, b_node⟩
  intro i
  split <;> simp

def seeds : Set P := {1, a, b}

private theorem ab_step : a * b ∈ grow seeds := by
  rw [a_node, b_node, node_mul]
  refine ⟨_, _, ?_, rfl⟩
  intro i
  fin_cases i
  · change (1 : P) * 1 ∈ seeds
    simp [seeds]
  · change (1 : P) * b ∈ seeds
    simp [seeds]
  · change a * 1 ∈ seeds
    simp [seeds]

private theorem ba_step : b * a ∈ grow seeds := by
  rw [b_node, a_node, node_mul]
  refine ⟨_, _, ?_, rfl⟩
  intro i
  fin_cases i
  · change (1 : P) * a ∈ seeds
    simp [seeds]
  · change (1 : P) * 1 ∈ seeds
    simp [seeds]
  · change b * 1 ∈ seeds
    simp [seeds]

theorem seeds_mul {x y : P} (hx : x ∈ seeds) (hy : y ∈ seeds) : x * y ∈ grow seeds := by
  have h1 : (1 : P) ∈ grow seeds :=
    ⟨1, fun _ => 1, fun _ => by simp [seeds], node_one.symm⟩
  have ha : a ∈ grow seeds :=
    grow_mono (S := {1, a}) (T := seeds) (by simp [seeds, Set.insert_subset_iff]) a_step
  have hb : b ∈ grow seeds :=
    grow_mono (S := {1, b}) (T := seeds) (by simp [seeds, Set.insert_subset_iff]) b_step
  simp only [seeds, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, a_sq, b_sq, h1, ha, hb, ab_step, ba_step]

private theorem ab_zero (w : List I) : (a * b) (0 :: w) = 1 :: w := rfl
private theorem ab_one (w : List I) : (a * b) (1 :: w) = 2 :: b w := rfl
private theorem ab_two (w : List I) : (a * b) (2 :: w) = 0 :: a w := rfl

private theorem cube_zero (w : List I) : ((a * b) ^ 3) (0 :: w) = 0 :: (a * b) w := by
  rw [pow_succ (a * b) 2, pow_two, Equiv.Perm.mul_apply, ab_zero,
    Equiv.Perm.mul_apply, ab_one, ab_two, Equiv.Perm.mul_apply]

private theorem cube_pow (k : ℕ) (w : List I) :
    (((a * b) ^ 3) ^ k) (0 :: w) = 0 :: ((a * b) ^ k) w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' ((a * b) ^ 3) k, Equiv.Perm.mul_apply, ih, cube_zero,
      pow_succ' (a * b) k, Equiv.Perm.mul_apply (a * b) ((a * b) ^ k)]

/- The root cycle forces every period to be a multiple of three. -/
private theorem three_dvd_period (n : ℕ) (hn : (a * b) ^ n = 1) : 3 ∣ n := by
  have e : (a * b) ^ (n % 3) * ((a * b) ^ 3) ^ (n / 3) = 1 := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, hn]
  have h := congrArg (fun z : P => z [0]) e
  change ((a * b) ^ (n % 3)) ((((a * b) ^ 3) ^ (n / 3)) [0]) = [0] at h
  rw [cube_pow] at h
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1, pow_one, ab_zero] at h
    exact False.elim ((by decide : (1 : I) ≠ 0) (List.cons.inj h).1)
  · rw [h2, pow_two, Equiv.Perm.mul_apply, ab_zero, ab_one] at h
    exact False.elim ((by decide : (2 : I) ≠ 0) (List.cons.inj h).1)

theorem infinite_ab : ¬ IsOfFinOrder (a * b) := by
  intro ht
  have hp : 0 < orderOf (a * b) := orderOf_pos_iff.mpr ht
  obtain ⟨k, hk⟩ := three_dvd_period _ (pow_orderOf_eq_one (a * b))
  have h : ((a * b) ^ 3) ^ k = 1 := by
    rw [← pow_mul, ← hk, pow_orderOf_eq_one]
  have hs : (a * b) ^ k = 1 := by
    apply Equiv.ext
    intro w
    have e := congrArg (fun z : P => z (0 :: w)) h
    change (((a * b) ^ 3) ^ k) (0 :: w) = 0 :: w at e
    rw [cube_pow] at e
    exact (List.cons.inj e).2
  have hl := orderOf_le_of_pow_eq_one (by omega : 0 < k) hs
  omega

end K965

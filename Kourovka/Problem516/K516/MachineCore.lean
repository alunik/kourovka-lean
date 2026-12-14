import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Function.Basic

/-! A counter program has increment, sequencing and a destructive while loop.
The body can modify the tested register. No bound on the number of iterations
is imposed. A proof of Runs witnesses a finite terminating computation. -/

namespace K516.Counter

abbrev Mem := ℕ → ℕ

def put (s : Mem) (i v : ℕ) : Mem := Function.update s i v
def up (s : Mem) (i : ℕ) := put s i (s i + 1)
def down (s : Mem) (i : ℕ) := put s i (s i - 1)

@[simp] theorem put_self (s : Mem) (i v : ℕ) : put s i v i = v := Function.update_self ..
@[simp] theorem put_other {i j : ℕ} (h : j ≠ i) (s : Mem) (v : ℕ) :
    put s i v j = s j := Function.update_of_ne h ..

theorem restore (s : Mem) (i : ℕ) (h : s i ≠ 0) : up (down s i) i = s := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [up, down, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
  · simp [up,down,hj]

inductive Cmd
  | skip
  | inc (i : ℕ)
  | seq (c d : Cmd)
  | loop (i : ℕ) (body : Cmd)

open Cmd

inductive Runs : Cmd → Mem → Mem → Prop
  | skip {s} : Runs .skip s s
  | inc {s i} : Runs (.inc i) s (up s i)
  | seq {s t u c d} : Runs c s t → Runs d t u → Runs (.seq c d) s u
  | done {s i c} : s i = 0 → Runs (.loop i c) s s
  | more {s t u i c} : s i ≠ 0 → Runs c (down s i) t → Runs (.loop i c) t u →
      Runs (.loop i c) s u

theorem Runs.unique {c s t u} (ht : Runs c s t) (hu : Runs c s u) : t = u := by
  induction ht generalizing u with
  | skip => cases hu; rfl
  | inc => cases hu; rfl
  | seq _ _ h₁ h₂ =>
    cases hu with
    | seq h k => cases h₁ h; exact h₂ k
  | done h =>
    cases hu with
    | done => rfl
    | more h' => exact (h' h).elim
  | more h _ _ h₁ h₂ =>
    cases hu with
    | done h' => exact (h h').elim
    | more _ a b => cases h₁ a; exact h₂ b

/-- Iterate a body that adds a fixed vector with zero in the loop register. -/
theorem additive_loop (i : ℕ) (c : Cmd) (a : Mem) (hz : a i = 0)
    (hc : ∀ s, ∃ t, Runs c s t ∧ ∀ j, t j = s j + a j) (s : Mem) :
    ∃ t, Runs (loop i c) s t ∧ t i = 0 ∧ ∀ j, j ≠ i → t j = s j + s i * a j := by
  generalize he : s i = n
  induction n generalizing s with
  | zero => exact ⟨s,.done he,he,fun j _ => by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,hv'⟩ := hc (down s i)
    have hi : v i = n := by simp [hv',hz,down,he]
    obtain ⟨t,ht,hti,htj⟩ := ih v hi
    refine ⟨t,.more (by omega) hv ht, hti, fun j hj => ?_⟩
    rw [htj j hj, hv' j, down, put_other hj, Nat.succ_mul]
    omega

def clear (i : ℕ) : Cmd := loop i skip

theorem clear_run (i : ℕ) (s : Mem) : Runs (clear i) s (put s i 0) := by
  obtain ⟨t,ht,hi,hj⟩ := additive_loop i skip (fun _ => 0) rfl
    (fun s => ⟨s,.skip,fun _ => rfl⟩) s
  have h : t = put s i 0 := by
    funext j
    by_cases k : j = i
    · subst j; simp [hi]
    · simp [hj j k,k]
  exact h ▸ ht

def move (i j : ℕ) : Cmd := seq (clear j) (loop i (inc j))

theorem move_run {i j : ℕ} (hij : i ≠ j) (s : Mem) :
    ∃ t, Runs (move i j) s t ∧ t j = s i ∧ ∀ k, k ≠ i → k ≠ j → t k = s k := by
  have h : ∀ v, ∃ w, Runs (inc j) v w ∧ ∀ k, w k = v k + if k = j then 1 else 0 := by
    intro v
    refine ⟨_,.inc,fun k => ?_⟩
    by_cases he : k = j
    · subst k; simp [up]
    · simp [up,he]
  obtain ⟨t,ht,_,hv⟩ := additive_loop i (inc j) (fun k => if k = j then 1 else 0)
    (by simp [hij]) h (put s j 0)
  refine ⟨t,.seq (clear_run j s) ht,?_, fun k hi hj => ?_⟩
  · simp [hv j hij.symm,hij]
  · simp [hv k hi,hj]

def copy (i d : ℕ) : Cmd :=
  seq (clear d) (seq (clear (d+1)) (seq (loop i (seq (inc d) (inc (d+1)))) (move (d+1) i)))

theorem copy_run {i d : ℕ} (hid : i < d) (s : Mem) :
    ∃ t, Runs (copy i d) s t ∧ t d = s i ∧ ∀ k < d, t k = s k := by
  let a (k : ℕ) := if k = d ∨ k = d+1 then 1 else 0
  have h : ∀ v, ∃ w, Runs (seq (inc d) (inc (d+1))) v w ∧ ∀ k, w k = v k + a k := by
    intro v
    refine ⟨_,.seq .inc .inc,fun k => ?_⟩
    by_cases he : k = d
    · subst k; simp [up,a]
    by_cases he' : k = d+1
    · subst k; simp [up,a]
    · simp [up,a,he,he']
  obtain ⟨v,hv,_,hv'⟩ := additive_loop i _ a (by simp [a,show i ≠ d by omega,
    show i ≠ d+1 by omega]) h (put (put s d 0) (d+1) 0)
  obtain ⟨t,ht,hti,ht'⟩ := move_run (i := d+1) (j := i) (by omega) v
  refine ⟨t,.seq (clear_run d s) (.seq (clear_run (d+1) _) (.seq hv ht)),?_,?_⟩
  · rw [ht' d (by omega) (by omega),hv' d (by omega)]
    simp [a,show i ≠ d by omega,show i ≠ d+1 by omega]
  intro k hk
  by_cases he : k = i
  · subst k
    rw [hti,hv' (d+1) (by omega)]
    simp [a,show i ≠ d by omega,show i ≠ d+1 by omega]
  · rw [ht' k (by omega) he,hv' k he]
    simp [a,show k ≠ d by omega,show k ≠ d+1 by omega]

end K516.Counter

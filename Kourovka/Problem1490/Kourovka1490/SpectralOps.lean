import Mathlib

/-!
# Polynomial shift operators on the three Jacobi indices

An array has no contribution at a frequency tuple if it is annihilated by
a product of linear forms whose values there are all nonzero. This condition
is stable under addition, further filtering and cyclic permutation.
-/

namespace Kourovka1490.Spectral
noncomputable section

abbrev Triple := ℕ → ℕ → ℕ → ℂ

def rot (f : Triple) : Triple := fun i j k => f j k i

structure Form where
  const : ℂ
  fst : ℂ
  snd : ℂ
  thd : ℂ

def Form.eval (v : Form) (x y z : ℂ) : ℂ := v.const + v.fst*x + v.snd*y + v.thd*z

def Form.cycle (v : Form) : Form := ⟨v.const, v.thd, v.fst, v.snd⟩

def act (v : Form) (f : Triple) : Triple := fun i j k =>
  v.const*f i j k + v.fst*f (i+1) j k + v.snd*f i (j+1) k + v.thd*f i j (k+1)

def ops : List Form → Triple → Triple
  | [], f => f
  | v :: l, f => act v (ops l f)

set_option maxHeartbeats 600000 in
theorem act_comm (u v : Form) (f : Triple) : act u (act v f) = act v (act u f) := by
  funext i j k
  simp only [act]
  ring

theorem ops_perm {l m : List Form} (h : l.Perm m) (f : Triple) : ops l f = ops m f := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [ops, ih]
  | swap a b l => exact act_comm _ _ _
  | trans h h' ih ih' => exact ih.trans ih'

theorem ops_append (l m : List Form) (f : Triple) :
    ops (l ++ m) f = ops l (ops m f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ops, ih]

theorem ops_comm (l m : List Form) (f : Triple) :
    ops l (ops m f) = ops m (ops l f) := by
  rw [← ops_append, ← ops_append]
  exact ops_perm List.perm_append_comm f

theorem ops_zero (l : List Form) : ops l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => funext i j k; simp [ops, ih, act]

theorem ops_add (l : List Form) (f g : Triple) :
    ops l (f + g) = ops l f + ops l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext i j k
    simp only [ops, ih, act, Pi.add_apply]
    ring

theorem ops_cycle (l : List Form) (f : Triple) :
    ops (l.map Form.cycle) (rot f) = rot (ops l f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext i j k
    simp only [List.map_cons, ops, ih, act, rot, Form.cycle]
    ring

def Pure (x y z : ℂ) (f : Triple) : Prop :=
  (∀ i j k, f (i+1) j k = x * f i j k) ∧
  (∀ i j k, f i (j+1) k = y * f i j k) ∧
  (∀ i j k, f i j (k+1) = z * f i j k)

theorem Pure.eval {x y z : ℂ} {f : Triple} (hf : Pure x y z f) (l : List Form)
    (i j k : ℕ) :
    ops l f i j k = (l.map (fun v => v.eval x y z)).prod * f i j k := by
  induction l generalizing i j k with
  | nil => simp [ops]
  | cons v l ih =>
    simp only [ops, act, ih, hf.1, hf.2.1, hf.2.2, List.map_cons, List.prod_cons, Form.eval]
    ring

/-- An annihilator which does not vanish at the specified tuple. -/
def CanKill (x y z : ℂ) (f : Triple) : Prop :=
  ∃ l : List Form, ops l f = 0 ∧ ∀ v ∈ l, v.eval x y z ≠ 0

variable {x y z : ℂ} {f g : Triple}

theorem CanKill.cycle (h : CanKill y z x f) : CanKill x y z (rot f) := by
  obtain ⟨l, hl, hv⟩ := h
  refine ⟨l.map Form.cycle, ?_, ?_⟩
  · rw [ops_cycle, hl]
    rfl
  · intro v hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    rw [show u.cycle.eval x y z = u.eval y z x by simp only [Form.eval, Form.cycle]; ring]
    exact hv _ hu

theorem CanKill.add (h : CanKill x y z f) (h' : CanKill x y z g) :
    CanKill x y z (f+g) := by
  obtain ⟨l, hl, hv⟩ := h
  obtain ⟨m, hm, hw⟩ := h'
  refine ⟨l ++ m, ?_, ?_⟩
  · rw [ops_add, ops_append, ops_append, ops_comm l m f, hl, hm, ops_zero, ops_zero, add_zero]
  · intro v hmem
    exact (List.mem_append.mp hmem).elim (hv v) (hw v)

theorem CanKill.filter (h : CanKill x y z f) (m : List Form) :
    CanKill x y z (ops m f) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, by rw [ops_comm, hl, ops_zero], hv⟩

theorem CanKill.of_cyclic_sum (hj : f + (rot f + rot (rot f)) = 0)
    (h₁ : CanKill y z x f) (h₂ : CanKill z x y f) : CanKill x y z f := by
  have hb : CanKill x y z (rot f) := h₁.cycle
  have hc : CanKill x y z (rot (rot f)) := h₂.cycle.cycle
  obtain ⟨l, hl, hv⟩ := hb.add hc
  have hh := congrArg (ops l) hj
  rw [ops_add, hl, add_zero, ops_zero] at hh
  exact ⟨l, hh, hv⟩

theorem CanKill.eq_zero (h : CanKill x y z f) (hf : Pure x y z f) : f = 0 := by
  obtain ⟨l, hl, hv⟩ := h
  have hn : (l.map (fun v => v.eval x y z)).prod ≠ 0 := by
    clear hl
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hv v (.head _)) (ih (fun w hw => hv w (.tail _ hw)))
  funext i j k
  have he := hf.eval l i j k
  rw [hl] at he
  exact (mul_eq_zero.mp (show (l.map (fun v => v.eval x y z)).prod * f i j k = 0
    from he.symm)).resolve_left hn

end
end Kourovka1490.Spectral

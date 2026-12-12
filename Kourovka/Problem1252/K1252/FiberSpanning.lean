import K1252.FiberWalk

/-! A transitive action admits a rooted spanning tree in the form used by
the edge-reduction construction, also for countably or arbitrarily large orbits. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Fiber

variable {D : Type} [LinearOrder D] {ι : Type}

inductive Reach (X : ι → Perm D) (p : D) : D → ℕ → Prop where
  | here : Reach X p p 0
  | forward {v : D} {n : ℕ} (i : ι) : Reach X p v n → Reach X p (act v (X i)) (n+1)
  | backward {v : D} {n : ℕ} (i : ι) : Reach X p v n → Reach X p (act v (X i)⁻¹) (n+1)

variable {X : ι → Perm D} {p : D}

theorem closure_walk (P : D → Prop) (he : ∀ v i, P v ↔ P (act v (X i))) (w : FreeGroup ι) :
    ∀ v, P v ↔ P (walk X v w) := by
  refine wordInd (fun u => ∀ v, P v ↔ P (walk X v u)) ?_ ?_ ?_ ?_ w
  · simp
  · intro i v; rw [walk_of]; exact he _ _
  · intro a b ha hb v
    rw [walk_mul]
    exact (ha _).trans (hb _)
  · intro a ha v
    simpa only [walk_cancel'] using (ha (walk X v a⁻¹)).symm

theorem reach_of_transitive (h : Function.Surjective (walk X p)) (v : D) :
    ∃ n, Reach X p v n := by
  have he : ∀ v i, (∃ n, Reach X p v n) ↔ (∃ n, Reach X p (act v (X i)) n) := by
    intro y i
    constructor
    · rintro ⟨n,hn⟩; exact ⟨n+1, .forward i hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n+1, by simpa using Reach.backward i hn⟩
  obtain ⟨w,rfl⟩ := h v
  exact (closure_walk (fun y => ∃ n, Reach X p y n) he w p).mp ⟨0,.here⟩

namespace Spanning

open Classical

variable (h : Function.Surjective (walk X p))

def depth (v : D) := Nat.find (reach_of_transitive h v)

theorem descent (v : D) (hv : v ≠ p) :
    ∃ u : D, depth h u < depth h v ∧
      (∃ i : ι, act u (X i) = v ∨ act v (X i) = u) := by
  have hh : ∀ n, Reach X p v n → ∃ u : D, depth h u < n ∧
      (∃ i : ι, act u (X i) = v ∨ act v (X i) = u) := by
    intro n hn
    cases hn with
    | here => exact (hv rfl).elim
    | @forward u k i hu =>
      exact ⟨u, Nat.lt_succ_of_le (Nat.find_min' _ hu), i, Or.inl rfl⟩
    | @backward u k i hu =>
      exact ⟨u, Nat.lt_succ_of_le (Nat.find_min' _ hu), i, Or.inr (act_cancel' _ _)⟩
  exact hh (depth h v) (Nat.find_spec _)

def prior (v : D) (hv : v ≠ p) := (descent h v hv).choose

theorem prior_lt (v : D) (hv : v ≠ p) : depth h (prior h v hv) < depth h v :=
  (descent h v hv).choose_spec.1

def via (v : D) (hv : v ≠ p) := (descent h v hv).choose_spec.2.choose

theorem prior_edge (v : D) (hv : v ≠ p) :
    act (prior h v hv) (X (via h v hv)) = v ∨ act v (X (via h v hv)) = prior h v hv :=
  (descent h v hv).choose_spec.2.choose_spec

def letter (v : D) (hv : v ≠ p) : FreeGroup ι :=
  if act (prior h v hv) (X (via h v hv)) = v then FreeGroup.of (via h v hv)
  else (FreeGroup.of (via h v hv))⁻¹

theorem walk_letter (v : D) (hv : v ≠ p) :
    walk X (prior h v hv) (letter h v hv) = v := by
  unfold letter
  split_ifs with e
  · rw [walk_of, e]
  · have a := (prior_edge h v hv).resolve_left e
    rw [← a, ← walk_of, walk_cancel]

def path (v : D) : FreeGroup ι :=
  if hv : v = p then 1 else path (prior h v hv) * letter h v hv
termination_by depth h v
decreasing_by exact prior_lt h v hv

@[simp] theorem path_root : path h p = 1 := by rw [path, dif_pos rfl]

theorem path_step (v : D) (hv : v ≠ p) :
    path h v = path h (prior h v hv) * letter h v hv := by rw [path, dif_neg hv]

theorem reach_path (v : D) : walk X p (path h v) = v := by
  by_cases hv : v = p
  · subst v; simp
  · rw [path_step h v hv, walk_mul, reach_path (prior h v hv), walk_letter]
termination_by depth h v
decreasing_by exact prior_lt h v hv

theorem path_connected (P : D → Prop) (hp : P p)
    (hedge : ∀ e : D × ι, path h e.1 * FreeGroup.of e.2 = path h (dst X e) →
      (P e.1 ↔ P (dst X e))) (v : D) : P v := by
  by_cases hv : v = p
  · exact hv.symm ▸ hp
  · have prev := path_connected P hp hedge (prior h v hv)
    have hs := path_step h v hv
    unfold letter at hs
    split_ifs at hs with e
    · have ht := hedge (prior h v hv, via h v hv)
      simp only [dst, e] at ht
      exact (ht hs.symm).mp prev
    · have hback := (prior_edge h v hv).resolve_left e
      have ht := hedge (v, via h v hv)
      simp only [dst, hback] at ht
      exact (ht (by rw [hs, inv_mul_cancel_right])).mpr prev
termination_by depth h v
decreasing_by exact prior_lt h v hv

end Spanning

def Tree.of_transitive (h : Function.Surjective (walk X p)) : Tree X p where
  rep := Spanning.path h
  root := Spanning.path_root h
  reaches := Spanning.reach_path h
  connected := Spanning.path_connected h

end K1252.Fiber

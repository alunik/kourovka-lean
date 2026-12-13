import K1715.Base

namespace K1715.Tests

variable {G : Type} [Group G] [DecidableEq G] (T : Tests G)

omit [DecidableEq G] in
private theorem fails_somewhere (g : G) (hg : g ≠ 1) : ∃ j, g ∉ T.H j := by
  by_contra h
  exact hg (T.sep g (fun j => by by_contra hn; exact h ⟨j, hn⟩))

def level (g : G) : ℕ :=
  letI : ∀ j, Decidable (g ∈ T.H j) := fun j => T.mem j g
  if hg : g = 1 then 0 else Nat.find (T.fails_somewhere g hg)

theorem level_fail (g : G) (h : g ≠ 1) : g ∉ T.H (T.level g) := by
  let _ : ∀ j, Decidable (g ∈ T.H j) := fun j => T.mem j g
  unfold level
  rw [dite_eq_right h]
  exact Nat.find_spec (T.fails_somewhere g h)

theorem level_before (g : G) (j : ℕ) (h : j < T.level g) : g ∈ T.H j := by
  let _ : ∀ j, Decidable (g ∈ T.H j) := fun j => T.mem j g
  by_cases hg : g = 1
  · rw [hg]
    exact (T.H j).one_mem
  · unfold level at h
    rw [dite_eq_right hg] at h
    exact not_not.mp (Nat.find_min (T.fails_somewhere g hg) h)

def Same (a b : G) : Prop :=
  a ≠ 1 ∧ b ≠ 1 ∧ T.level a = T.level b ∧ a⁻¹ * b ∈ T.H (T.level a)

def Legal (D : Set G) (w : List G) : Prop :=
  (∀ a ∈ w, a ∈ D) ∧ w.Pairwise (fun x y => T.level x < T.level y)

def Good (D : Set G) : Prop :=
  (∀ a ∈ D, a ≠ 1) ∧ (∀ a ∈ D, ∀ b ∈ D, T.Same a b → a = b)

instance instDecidableSame (a b : G) : Decidable (T.Same a b) :=
  letI := T.mem (T.level a) (a⁻¹ * b)
  inferInstanceAs (Decidable (a ≠ 1 ∧ b ≠ 1 ∧ T.level a = T.level b ∧
    a⁻¹ * b ∈ T.H (T.level a)))

private theorem same_symm {a b : G} (h : T.Same a b) : T.Same b a := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  rw [← h.2.2.1]
  simpa only [mul_inv_rev, inv_inv] using (T.H _).inv_mem h.2.2.2

private theorem advances {a b : G} (h : T.Same a b) (hne : a⁻¹ * b ≠ 1) :
    T.level a < T.level (a⁻¹ * b) := by
  by_contra! hle
  apply T.level_fail _ hne
  rcases hle.eq_or_lt with he | ht
  · rw [he]
    exact h.2.2.2
  · exact (T.H _).mul_mem ((T.H _).inv_mem (T.level_before a _ ht))
      (T.level_before b _ (ht.trans_eq h.2.2.1))

omit [Group G] in
private theorem shorter {U : List G} {a : G} (ha : a ∈ U) :
    (U.erase a).length < U.length := by
  rw [List.length_erase_of_mem ha]
  exact Nat.sub_lt (List.length_pos_of_mem ha) (by decide)

/-- Search the remaining dictionary U. Entries removed from U remain in B. -/
private def loop (B U : List G) (g : G) : List G × List G :=
  if g = 1 then (B, [])
  else
    match _h : U.find? (fun a => decide (T.Same a g)) with
    | none => (B ++ [g], [g])
    | some a =>
      let r := loop B (U.erase a) (a⁻¹ * g)
      (r.1, a :: r.2)
termination_by U.length
decreasing_by exact shorter (List.mem_of_find?_eq_some _h)

def step (B : List G) (g : G) : List G × List G := T.loop B B g

private theorem good_append {B : List G} {g : G} (h : T.Good {x | x ∈ B})
    (hg : g ≠ 1) (fresh : ∀ a ∈ B, ¬ T.Same a g) :
    T.Good {x | x ∈ B ++ [g]} := by
  constructor
  · intro a ha
    change a ∈ B ++ [g] at ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact h.1 _ ha
    · exact hg
  · intro a ha b hb hab
    change a ∈ B ++ [g] at ha
    change b ∈ B ++ [g] at hb
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact h.2 _ ha _ hb hab
      · exact (fresh _ ha hab).elim
    · rcases hb with hb | rfl
      · exact (fresh _ hb (T.same_symm hab)).elim
      · rfl

private def Correct (B : List G) (g : G) (r : List G × List G) : Prop :=
  (∀ x ∈ B, x ∈ r.1) ∧ T.Good {x | x ∈ r.1} ∧ T.Legal {x | x ∈ r.1} r.2 ∧
    r.2.prod = g ∧ ∀ x ∈ r.2, T.level g ≤ T.level x

private theorem correct_cons {B : List G} {g a : G} {r : List G × List G}
    (ha : a ∈ B) (hs : T.Same a g) (hr : T.Correct B (a⁻¹ * g) r)
    (hne : r.2 ≠ [] → a⁻¹ * g ≠ 1) :
    T.Correct B g (r.1, a :: r.2) := by
  have hlt : ∀ x ∈ r.2, T.level a < T.level x := by
    intro x hx
    have hn : r.2 ≠ [] := by
      intro he
      rw [he] at hx
      exact List.not_mem_nil hx
    exact (T.advances hs (hne hn)).trans_le (hr.2.2.2.2 x hx)
  refine ⟨hr.1, hr.2.1, ⟨?_, List.pairwise_cons.mpr ⟨hlt, hr.2.2.1.2⟩⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr.1 _ ha
    · exact hr.2.2.1.1 _ hx
  · change (a :: r.2).prod = g
    rw [List.prod_cons, hr.2.2.2.1, mul_inv_cancel_left]
  · intro x hx
    rw [← hs.2.2.1]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (hlt x hx).le

/-- Until the residual reaches the identity, every entry of B at or above
its level is still in the search list. -/
private theorem loop_correct {B : List G} (hB : T.Good {x | x ∈ B})
    (U : List G) (g : G) (sub : ∀ x ∈ U, x ∈ B)
    (avail : g ≠ 1 → ∀ x ∈ B, T.level g ≤ T.level x → x ∈ U) :
    T.Correct B g (T.loop B U g) := by
  rw [loop]
  split
  · rename_i he
    exact ⟨fun _ hx => hx, hB, by simp [Legal], by simp [he], by simp⟩
  · rename_i hg
    split
    · rename_i hf
      have fresh : ∀ x ∈ B, ¬ T.Same x g := by
        intro x hx hs
        have hu := avail hg x hx hs.2.2.1.symm.le
        exact List.find?_eq_none.mp hf x hu (decide_eq_true hs)
      exact ⟨fun _ hx => List.mem_append_left _ hx, T.good_append hB hg fresh,
        by simp [Legal], by simp, by simp⟩
    · rename_i a hf
      have ha : a ∈ U := List.mem_of_find?_eq_some hf
      have hd := List.find?_some hf
      have hs : T.Same a g := of_decide_eq_true hd
      have next : a⁻¹ * g ≠ 1 → ∀ x ∈ B, T.level (a⁻¹ * g) ≤ T.level x →
          x ∈ U.erase a := by
        intro hn x hx hl
        have hu : T.level a < T.level x := (T.advances hs hn).trans_le hl
        have hxa : x ≠ a := by
          intro he
          rw [he] at hu
          exact (lt_irrefl _ hu)
        exact (List.mem_erase_of_ne hxa).mpr (avail hg x hx (hs.2.2.1.symm.le.trans hu.le))
      have hr := loop_correct hB (U.erase a) (a⁻¹ * g)
        (fun x hx => sub x (List.mem_of_mem_erase hx)) next
      refine T.correct_cons (sub _ ha) hs hr ?_
      intro hn he
      rw [loop, ite_eq_left he] at hn
      exact hn rfl
termination_by U.length
decreasing_by exact shorter ha

theorem step_spec (B : List G) (g : G) (h : T.Good {x | x ∈ B}) :
    (∀ x ∈ B, x ∈ (T.step B g).1) ∧ T.Good {x | x ∈ (T.step B g).1} ∧
      T.Legal {x | x ∈ (T.step B g).1} (T.step B g).2 ∧ (T.step B g).2.prod = g := by
  have hr := T.loop_correct h B g (fun _ hx => hx) (fun _ _ hx _ => hx)
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩

end K1715.Tests

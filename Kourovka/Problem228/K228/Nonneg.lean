import K228.Rule

namespace K228.Word.Rule

universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable {C : Sys G} {s : Word C → ℤ}

private theorem strict_case {a b c : ℤ} (hc : 0 < c) (h : 0 < a ∨ 0 < b) :
    0 ≤ c ∧ (c = 0 ↔ a = 0 ∧ b = 0) :=
  ⟨hc.le, fun he => (hc.ne' he).elim, fun ⟨ha, hb⟩ =>
    (h.elim (fun hp => hp.ne' ha) (fun hp => hp.ne' hb)).elim⟩

private theorem tails (r : Rule s) (u w : Word C) (h : u.l ++ w.l = []) :
    0 ≤ s u → 0 ≤ s w → 0 ≤ s (u*w) ∧ (s (u*w) = 0 ↔ s u = 0 ∧ s w = 0) := by
  obtain ⟨hu, hw⟩ := List.append_eq_nil_iff.mp h
  have ou : Out u := by simp [Out, hu]
  have ow : Out w := by simp [Out, hw]
  have op : Out (u*w) := by simp [Out, hu, hw]
  simp only [r.hout u ou, r.hout w ow, r.hout _ op, mul_g, mark_nonneg, mark_eq]
  intro a b
  have l : u.g ≤ u.g * w.g := by simpa using mul_le_mul_right b u.g
  have k : w.g ≤ u.g * w.g := by simpa using mul_le_mul_left a w.g
  exact ⟨a.trans l, fun he => ⟨le_antisymm (l.trans_eq he) a, le_antisymm (k.trans_eq he) b⟩,
    fun ⟨he, hf⟩ => by rw [he, hf, one_mul]⟩

/-- Every element of the cut is strictly below this tail. -/
private def Above (d : Cut G) (g : G) : Prop := ∀ z ∈ d.val, z < g

private theorem above_prod {d : Cut G} {g h : G}
    (a : g ∈ d.val ∨ Above d g) (b : h ∈ d.val ∨ Above d h)
    (he : ¬(g ∈ d.val ∧ h ∈ d.val)) : Above d (g*h) := by
  intro z hz
  rcases a with a | a <;> rcases b with b | b
  · exact (he ⟨a, b⟩).elim
  · simpa using mul_lt_mul_right (b _ (d.val.mul_mem (d.val.inv_mem a) hz)) g
  · simpa using mul_lt_mul_left (a _ (d.val.mul_mem hz (d.val.inv_mem b))) h
  · exact (a z hz).trans (by simpa using mul_lt_mul_right (b 1 d.val.one_mem) g)

private theorem above_of_outer (r : Rule s) {d : Cut G} {w : Word C}
    (hw : Under d w) (hs : 0 ≤ s w) (hn : w.g ∉ d.val) : Above d w.g ∧ 0 < s w := by
  rw [r.hout w (hw.out hn), mark_nonneg] at hs
  rw [r.hout w (hw.out hn), mark_pos]
  exact ⟨fun _ hz => cut_big hn hs hz, cut_big hn hs d.val.one_mem⟩

/-- The product tail must miss the original cut and its translate.
Membership in the translated cut would put the reversed product in the original cut. -/
private theorem out_prod {d : Cut G} {u w : Word C} (hu : Under d u) (hw : Under d w)
    (hp : Above d (u.g*w.g)) (hr : Above d (w.g*u.g)) : Out (u*w) := by
  intro a ha he
  rcases List.mem_append.mp ha with h | h
  · exact (lt_irrefl _) (hp _ (Prod.Lex.monotone_fst _ _ (hu a h) he))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    change u.g * w.g ∈ (turn (u.g * b.r) b.d).val at he
    rw [← turn_turn, mem_turn] at he
    have hm : w.g * u.g ∈ (turn b.r b.d).val := by simpa using he
    exact (lt_irrefl _) (hr _ (Prod.Lex.monotone_fst _ _ (hw b hb) hm))

private theorem exterior (r : Rule s) {d : Cut G} {u w : Word C}
    (hu : Under d u) (hw : Under d w) (he : ¬(u.g ∈ d.val ∧ w.g ∈ d.val))
    (a : 0 ≤ s u) (b : 0 ≤ s w) :
    0 ≤ s (u*w) ∧ (s (u*w) = 0 ↔ s u = 0 ∧ s w = 0) := by
  have gu := or_iff_not_imp_left.mpr (fun h => (above_of_outer r hu a h).1)
  have gw := or_iff_not_imp_left.mpr (fun h => (above_of_outer r hw b h).1)
  have hp := above_prod gu gw he
  have hr := above_prod gw gu (fun h => he h.symm)
  apply strict_case
  · rw [r.hout _ (out_prod hu hw hp hr), mark_pos, mul_g]
    exact hp _ d.val.one_mem
  · by_cases h : u.g ∈ d.val
    · exact .inr (above_of_outer r hw b (fun k => he ⟨h, k⟩)).2
    · exact .inl (above_of_outer r hu a h).2

private theorem shift_nonneg (r : Rule s) {d : Cut G} {u : Word C}
    (hu : Under d u) (gu : u.g ∈ d.val) (a : 0 ≤ s u) : 0 ≤ (eval d u).b := by
  by_cases h : (eval d u).b = 0
  · exact le_of_eq h.symm
  rw [r.htest _ _ hu gu, ite_eq_right h, mark_nonneg] at a
  exact a

private theorem shift_strict (r : Rule s) {d : Cut G} {u : Word C}
    (hu : Under d u) (gu : u.g ∈ d.val) (a : 0 < (eval d u).b) : 0 < s u := by
  rw [r.htest _ _ hu gu, ite_eq_right a.ne', mark_pos]
  exact a

private theorem interior (r : Rule s) {d : Cut G} {u w : Word C}
    (hu : Under d u) (hw : Under d w) (gu : u.g ∈ d.val) (gw : w.g ∈ d.val)
    (ht : Has d u ∨ Has d w)
    (ih : ∀ v z : Word C, v.len + z.len < u.len + w.len →
      0 ≤ s v → 0 ≤ s z → 0 ≤ s (v*z) ∧ (s (v*z) = 0 ↔ s v = 0 ∧ s z = 0))
    (a : 0 ≤ s u) (b : 0 ≤ s w) :
    0 ≤ s (u*w) ∧ (s (u*w) = 0 ↔ s u = 0 ∧ s w = 0) := by
  have hp := hu.mul hw (st_mem gu)
  have gp : (u*w).g ∈ d.val := d.val.mul_mem gu gw
  have ha := shift_nonneg r hu gu a
  have hb := shift_nonneg r hw gw b
  have hsum : (eval d (u*w)).b = (eval d u).b + (eval d w).b := by
    rw [eval_mul d u w gu, Eval.mul_b]
  rcases ha.eq_or_lt with ea | sa
  · rcases hb.eq_or_lt with eb | sb
    · have ep : (eval d (u*w)).b = 0 := by rw [hsum, ← ea, ← eb, zero_add]
      have eu := r.htest d u hu gu
      have ew := r.htest d w hw gw
      rw [ite_eq_left ea.symm] at eu
      rw [ite_eq_left eb.symm] at ew
      rw [eu] at a
      rw [ew] at b
      rw [r.htest d _ hp gp, ite_eq_left ep, eu, ew]
      refine first_mul _ _ _ (r.wf d u) (r.wf d w) (r.wf d (u*w)) ?_ a b
      intro x
      rw [eval_mul d u w gu, Eval.mul_f, ← ea, sub_zero]
      apply ih
      rcases ht with ht | ht
      · exact Nat.add_lt_add_of_lt_of_le (eval_len_lt d u ht _) (eval_len_le d w _)
      · exact Nat.add_lt_add_of_le_of_lt (eval_len_le d u _) (eval_len_lt d w ht _)
    · apply strict_case _ (.inr (shift_strict r hw gw sb))
      apply shift_strict r hp gp
      rw [hsum, ← ea, zero_add]
      exact sb
  · apply strict_case _ (.inl (shift_strict r hu gu sa))
    apply shift_strict r hp gp
    rw [hsum]
    exact add_pos_of_pos_of_nonneg sa hb

/-- Sign closure and its exact zero case, by induction on the sum of list lengths. -/
theorem nonneg (r : Rule s) (u w : Word C) :
    0 ≤ s u → 0 ≤ s w → 0 ≤ s (u*w) ∧ (s (u*w) = 0 ↔ s u = 0 ∧ s w = 0) := by
  suffices ∀ n : ℕ, ∀ v z : Word C, v.len + z.len < n →
      0 ≤ s v → 0 ≤ s z → 0 ≤ s (v*z) ∧ (s (v*z) = 0 ↔ s v = 0 ∧ s z = 0) from
    this _ u w (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro v z h
    exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro v z h
    by_cases empty : v.l ++ z.l = []
    · exact tails r v z empty
    obtain ⟨k, d, hv, hz, ht⟩ := top_two v z empty
    rw [← r.hnorm k v, ← r.hnorm k z, ← r.hnorm k (v*z), norm_mul]
    by_cases hd : (norm k v).g ∈ d.val ∧ (norm k z).g ∈ d.val
    · apply interior r hv hz hd.1 hd.2 ht
      intro x y hxy
      rw [len_norm, len_norm] at hxy
      exact ih x y (hxy.trans_le (Nat.le_of_lt_succ h))
    · exact exterior r hv hz hd

end K228.Word.Rule

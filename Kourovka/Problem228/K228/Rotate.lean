import K228.Rule

/-! Cyclic invariance and cancellation of a word against its star.
Both arguments descend on the number of letters. -/
noncomputable section
namespace K228.Word
universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
variable {C : Sys G} {s : Word C → ℤ}

private def front (w : Word C) : Word C := ⟨w.l, 1⟩

omit [MulLeftMono G] [MulRightMono G] in
private theorem split_tail (w : Word C) : front w * tail w.g = w := by
  apply Word.ext <;> simp [front]

omit [MulLeftMono G] [MulRightMono G] in
private theorem trim_tail (w : Word C) : w * tail w.g⁻¹ = front w := by
  apply Word.ext <;> simp [front]

private theorem Rule.slide (r : Rule s) (u v : Word C) :
    s (v*u) = s ((tail u.g * v) * front u) := by
  rw [← r.hnorm u.g (v*u), norm_eq, ← trim_tail, mul_assoc, mul_assoc, mul_assoc]

private theorem Rule.rotate_out (r : Rule s) (d : Cut G) (u v : Word C)
    (hu : Under d u) (hv : Under d v) (hg : u.g = 1) (ho : v.g ∉ d.val) :
    s (u*v) = s (v*u) := by
  have left : Out (u*v) := (hu.mul hv (by simp [hg])).out (by simpa [hg] using ho)
  have right : Out (v*u) := by
    intro a ha hm
    simp only [mul_g, hg, mul_one] at hm
    rcases List.mem_append.mp ha with h | h
    · exact hv.out ho _ h hm
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      change v.g ∈ (turn (v.g*b.r) b.d).val at hm
      rw [← turn_turn, mem_turn, inv_mul_cancel, one_mul] at hm
      exact ho (Prod.Lex.monotone_fst _ _ (hu b hb) hm)
  rw [r.hout _ left, r.hout _ right, mul_g, mul_g, hg, one_mul, mul_one]

private theorem Rule.rotate_in (r : Rule s) (d : Cut G) (u v : Word C)
    (hu : Under d u) (hv : Under d v) (hu' : u.g ∈ d.val) (hv' : v.g ∈ d.val)
    (ht : Has d u ∨ Has d v)
    (ih : ∀ a b : Word C, a.len + b.len < u.len + v.len → s (a*b) = s (b*a)) :
    s (u*v) = s (v*u) := by
  have cu := hu.mul hv (st_mem hu')
  have cv := hv.mul hu (st_mem hv')
  have sum : (eval d (u*v)).b = (eval d (v*u)).b := by
    rw [eval_mul d u v hu', eval_mul d v u hv', Eval.mul_b, Eval.mul_b, add_comm]
  rw [r.htest d _ cu (d.val.mul_mem hu' hv'), r.htest d _ cv (d.val.mul_mem hv' hu'), ← sum]
  by_cases h : (eval d (u*v)).b = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rw [eval_mul d u v hu', Eval.mul_b] at h
    have hs : Function.Surjective (fun z : (C d).X => z - (eval d u).b) :=
      fun z => ⟨z + (eval d u).b, add_sub_cancel_right _ _⟩
    rw [← first_comp _ _ (r.wf d (v*u)) (fun _ _ p => sub_lt_sub_right p _) hs]
    apply congrArg first
    funext z
    rw [eval_mul d u v hu', eval_mul d v u hv', Eval.mul_f, Eval.mul_f, sub_sub, h, sub_zero]
    apply ih
    rcases ht with ht|ht
    · exact Nat.add_lt_add_of_lt_of_le (eval_len_lt d u ht _) (eval_len_le d v _)
    · exact Nat.add_lt_add_of_le_of_lt (eval_len_le d u _) (eval_len_lt d v ht _)
  · rw [ite_eq_right h, ite_eq_right h]

private theorem Rule.rotate_step (r : Rule s) (u v : Word C) (h : u.g = 1)
    (ih : ∀ a b : Word C, a.len + b.len < u.len + v.len → s (a*b) = s (b*a)) :
    s (u*v) = s (v*u) := by
  by_cases hn : u.l ++ v.l = []
  · have he : u = 1 := Word.ext (List.append_eq_nil_iff.mp hn).1 h
    rw [he, one_mul, mul_one]
  obtain ⟨k,d,hu,hv,ht⟩ := top_two u v hn
  have hg : (norm k u).g = 1 := by simp [h]
  rw [← r.hnorm k (u*v), ← r.hnorm k (v*u), norm_mul, norm_mul]
  by_cases hv' : (norm k v).g ∈ d.val
  · apply r.rotate_in d _ _ hu hv (by rw [hg]; exact d.val.one_mem) hv' ht
    exact fun a b hab => ih a b (by simpa only [len_norm] using hab)
  · exact r.rotate_out d _ _ hu hv hg hv'

/-- Cyclic rotation does not change the recursively evaluated sign. -/
theorem Rule.rotate (r : Rule s) (u v : Word C) : s (u*v) = s (v*u) := by
  suffices aux : ∀ n : ℕ, ∀ a b : Word C, a.len + b.len = n → s (a*b) = s (b*a) from
    aux _ u v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    rw [r.slide a b]
    have hs : a*b = front a * (tail a.g * b) := by rw [← mul_assoc, split_tail]
    rw [hs]
    apply r.rotate_step _ _ rfl
    intro e f hef
    apply ih _ _ e f rfl
    rwa [len_mul, len_tail, zero_add, show (front a).len = a.len from rfl, hab] at hef

private theorem Rule.cancel_in (r : Rule s) (d : Cut G) (w : Word C) (h : Under d w)
    (hg : w.g ∈ d.val) (ht : Has d w)
    (ih : ∀ a : Word C, a.len < w.len → s (star a * a) = 0) :
    s (star w * w) = 0 := by
  have he := h.star' (st_mem hg)
  have hi : (star w).g ∈ d.val := d.val.inv_mem hg
  rw [r.htest d _ (he.mul h (st_mem hi)) (d.val.mul_mem hi hg)]
  rw [eval_mul d _ _ hi, eval_star d w hg, Eval.mul_b, Eval.star_b, neg_add_cancel,
      ite_eq_left rfl]
  apply first_all_zero
  intro z
  rw [Eval.mul_f, Eval.star_f, Eval.star_b, sub_neg_eq_add]
  exact ih _ (eval_len_lt d w ht _)

private theorem Rule.cancel_step (r : Rule s) (w : Word C) (h : w.g = 1)
    (ih : ∀ a : Word C, a.len < w.len → s (star a * a) = 0) :
    s (star w * w) = 0 := by
  by_cases hn : w.l = []
  · have he : w = 1 := Word.ext hn h
    simpa [he] using r.one
  obtain ⟨k,d,hw,ht⟩ := top_one w hn
  rw [← r.hnorm k (star w * w), norm_mul, norm_star]
  apply r.cancel_in d _ hw (by simp [h]) ht
  exact fun a ha => ih a (by simpa only [len_norm] using ha)

/-- The sign of a word preceded by its formal reverse is zero. -/
theorem Rule.cancel (r : Rule s) (w : Word C) : s (star w * w) = 0 := by
  suffices aux : ∀ n : ℕ, ∀ a : Word C, a.len = n → s (star a * a) = 0 from
    aux _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    have he : norm a.g⁻¹ (star (front a) * front a) = star a * a := by
      rw [norm_eq, inv_inv, mul_assoc, mul_assoc, split_tail]
      have hh := congrArg star (split_tail a)
      rw [star_mul, star_tail] at hh
      rw [← mul_assoc, hh]
    rw [← he, r.hnorm]
    apply r.cancel_step _ rfl
    intro b hb
    apply ih _ _ b rfl
    rwa [show (front a).len = a.len from rfl, ha] at hb

end K228.Word

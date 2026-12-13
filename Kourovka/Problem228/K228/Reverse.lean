import K228.Focus

noncomputable section
namespace K228.Word
universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] {C : Sys G}

private theorem out_star {w : Word C} (h : Out w) : Out (star w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  change w.g⁻¹ ∉ (turn (w.g⁻¹ * b.r) b.d).val
  rw [← turn_turn, mem_turn]
  simpa [mul_assoc] using h b (List.mem_reverse.mp hb)

omit [MulRightMono G] in
private theorem mark_inv (g : G) : mark 1 g⁻¹ = -mark 1 g := by
  have h := mark_mono (fun x => g * x) (fun _ _ h => mul_lt_mul_right h g) 1 g⁻¹
  simpa using h.symm.trans (mark_swap _ _)

private theorem mark_add_inv {X : Type u} [AddCommGroup X] [LinearOrder X]
    [IsOrderedAddMonoid X] (x : X) : mark 0 (-x) = -mark 0 x := by
  have h := mark_mono (fun y => x + y) (fun _ _ h => add_lt_add_right h x) 0 (-x)
  simpa using h.symm.trans (mark_swap _ _)

variable {s : Word C → ℤ}
private theorem Rule.reversal_top (r : Rule s) (d : Cut G) (w : Word C)
    (hu : Under d w) (ht : Has d w) (hg : w.g ∈ d.val)
    (ih : ∀ v : Word C, v.len < w.len → s (star v) = -s v) :
    s (star w) = -s w := by
  rw [r.htest d (star w) (hu.star' (st_mem hg)) (d.val.inv_mem hg),
    r.htest d w hu hg, eval_star d w hg, Eval.star_b]
  by_cases h : (eval d w).b = 0
  · rw [ite_eq_left (by rw [h,neg_zero]), ite_eq_left h]
    have he : (fun z => s ((star (eval d w)).f z)) =
        fun z => -s ((eval d w).f z) := by
      funext z
      rw [Eval.star_f, h, add_zero]
      exact ih _ (eval_len_lt d w ht z)
    rw [he,first_neg _ (r.wf d w)]
  · rw [ite_eq_right (neg_ne_zero.mpr h), ite_eq_right h, mark_add_inv]

theorem Rule.reversal (r : Rule s) (w : Word C) : s (star w) = -s w := by
  induction hn : w.len using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases ho : Out w
    · rw [r.hout _ (out_star ho),r.hout w ho,star_g,mark_inv]
    let p := Frame.find w ho
    rw [← r.hnorm p.k (star w), ← r.hnorm p.k w, norm_star]
    apply r.reversal_top p.d _ p.bound p.attained (p.inside ho)
    intro v hv
    rw [len_norm,hn] at hv
    exact ih v.len hv v rfl
end K228.Word

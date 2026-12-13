import K228.Focus

noncomputable section
namespace K228.Word
open Classical
universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] {C : Sys G}

theorem look_norm (d : Cut G) (s : St d) (w : Word C) (h : Has d w)
    (ih : ∀ (v : Word C), v.len < w.len → ∀ g, score (norm g v) = score v) :
    look d (norm s w) = look d w := by
  let e := (C d).lin s
  unfold look
  rw [eval_norm_b d s]
  have h0 : e 0 = 0 := map_zero e
  have he : ∀ x, e x = 0 ↔ x = 0 := fun x => by
    exact ⟨fun hh => e.injective (hh.trans h0.symm), fun hh => hh.symm ▸ h0⟩
  by_cases hb : (eval d w).b = 0
  · rw [ite_eq_left ((he _).mpr hb), ite_eq_left hb]
    have hf : (fun z => score ((eval d (norm (s:G) w)).f z)) =
        fun z => score ((eval d w).f (e.symm z)) := by
      funext z
      rw [eval_norm_f d s w hb]
      exact ih _ (eval_len_lt d w h _) _
    rw [hf]
    exact first_comp (fun z => score ((eval d w).f z)) e.symm (score_wf d w)
      e.symm.strictMono e.symm.surjective
  · rw [ite_eq_right (mt (he _).mp hb), ite_eq_right hb]
    have hh := mark_mono e e.strictMono 0 (eval d w).b
    rw [h0] at hh
    exact hh

theorem look_eq {d e : Cut G} {w v : Word C} (hw : Under d w) (pw : Has d w)
    (hv : Under e v) (pv : Has e v) (g : G) (he : norm g w = v)
    (ih : ∀ (u : Word C), u.len < w.len → ∀ k, score (norm k u) = score u) :
    look e v = look d w := by
  subst v
  obtain ⟨rfl,hg⟩ := frame_unique pw hw pv hv
  exact look_norm d ⟨g,hg⟩ w pw ih

theorem score_norm (g : G) (w : Word C) : score (norm g w) = score w := by
  induction hn : w.len using Nat.strong_induction_on generalizing w g with
  | h n ih =>
    by_cases hw : Out w
    · rw [score_out w hw, score_out _ ((norm_Out g w).mpr hw), mark_norm]
    have hv := mt (norm_Out g w).mp hw
    let p := Frame.find w hw
    let q := Frame.find (norm g w) hv
    rw [score_find _ hv, score_find _ hw]
    refine look_eq p.bound p.attained q.bound q.attained (q.k * g * p.k⁻¹) ?_ ?_
    · change norm _ (norm p.k w) = norm q.k (norm g w)
      rw [norm_norm, norm_norm, inv_mul_cancel_right]
    · intro u hu k
      rw [len_norm,hn] at hu
      exact ih u.len hu k u rfl

theorem score_test (d : Cut G) (w : Word C) (h : Under d w) (hg : w.g ∈ d.val) :
    score w = look d w := by
  by_cases ht : Has d w
  · have hn : ¬Out w := by
      obtain ⟨a,ha,he⟩ := ht
      intro ho
      apply ho a ha
      rw [he.1, (turn_eq _ _).mpr he.2]
      exact hg
    let p := Frame.find w hn
    rw [score_find w hn]
    exact look_eq h ht p.bound p.attained p.k rfl (fun v _ k => score_norm k v)
  · have hn : ∀ a ∈ w.l, ¬At d a := fun a ha he => ht ⟨a,ha,he⟩
    unfold look
    rw [eval_lower d w hn, Eval.delta_b, ite_eq_left rfl]
    have hf : (fun z : (C d).X => score ((Eval.delta w).f z)) =
        fun z => if z = 0 then score w else 0 := by
      funext z
      rw [Eval.delta_f]
      split <;> simp [score_one]
    rw [hf,first_single]

theorem score_rule (C : Sys G) : Rule (score (C := C)) :=
  ⟨score_out,score_norm,score_test⟩
end K228.Word

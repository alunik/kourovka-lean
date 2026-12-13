import K228.Rule

noncomputable section
namespace K228.Word
open Classical
universe u
variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] {C : Sys G}

structure Frame (w : Word C) where
  k : G
  d : Cut G
  bound : Under d (norm k w)
  attained : Has d (norm k w)

variable {w : Word C}

theorem Frame.inside (p : Frame w) (h : ¬Out w) : (norm p.k w).g ∈ p.d.val := by
  by_contra he
  exact h ((norm_Out p.k w).mp (p.bound.out he))

def Frame.find (w : Word C) (h : ¬Out w) : Frame w :=
  Classical.choice (by
    have hl : w.l ≠ [] := fun he => h (by simp [Out,he])
    obtain ⟨k,d,hd,he⟩ := top_one w hl
    exact ⟨⟨k,d,hd,he⟩⟩)

theorem max_under {d e : Cut G} {g : G} (p : Has d w) (q : Under e (norm g w)) :
    shiftL g (diag d) ≤ diag e := by
  obtain ⟨a,ha,h⟩ := p
  rw [← (at_iff _ _).mp h,← lev_move]
  exact q _ (List.mem_map_of_mem ha)

theorem shiftL_inv (g : G) (j : Level G) : shiftL g (shiftL g⁻¹ j) = j := by
  simp [shiftL]

theorem frame_unique {d e : Cut G} {g : G} (p : Has d w) (b : Under d w)
    (q : Has e (norm g w)) (c : Under e (norm g w)) :
    d = e ∧ g ∈ St d := by
  have b' : Under d (norm g⁻¹ (norm g w)) := by simpa
  have back := shift_mono g (max_under q b')
  rw [shiftL_inv] at back
  have eq := le_antisymm (max_under p c) back
  simp only [shiftL,diag,ofLex_toLex,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq] at eq
  exact ⟨eq.2, (turn_eq _ _).mp (eq.1.trans eq.2.symm)⟩

theorem Frame.drop (p : Frame w) (z : (C p.d).X) :
    ((eval p.d (norm p.k w)).f z).len < w.len :=
  (eval_len_lt _ _ p.attained z).trans_eq (len_norm _ _)

def score (w : Word C) : ℤ :=
  if h : Out w then mark 1 w.g else
  let p := Frame.find w h
  let v := eval p.d (norm p.k w)
  if v.b = 0 then first (fun z => score (v.f z)) else mark 0 v.b
termination_by w.len
decreasing_by exact (Frame.find w h).drop z

theorem score_out (w : Word C) (h : Out w) : score w = mark 1 w.g := by
  rw [score, dite_eq_left h]
theorem score_one : score (1 : Word C) = 0 := by
  rw [score_out _ (by simp [Out]), one_g, mark_same]

def look (d : Cut G) (w : Word C) : ℤ :=
  if (eval d w).b = 0 then first (fun z => score ((eval d w).f z)) else mark 0 (eval d w).b

theorem score_find (w : Word C) (h : ¬Out w) :
    score w = look (Frame.find w h).d (norm (Frame.find w h).k w) := by
  rw [score, dite_eq_right h]
  rfl

theorem score_wf (d : Cut G) (w : Word C) :
    Set.IsWF {z | score ((eval d w).f z) ≠ 0} :=
  (eval_wf d w).mono (fun _ h he => h ((congrArg score he).trans score_one))

end K228.Word

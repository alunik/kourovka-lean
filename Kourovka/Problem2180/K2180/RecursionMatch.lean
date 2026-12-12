import K2180.RecursionReserve

/-! Invariance under relabeling the active correction fibers. -/
namespace K2180.Recursion
open Set
noncomputable section
variable {α γ β : Type*} {e : α → Chart} {e' : γ → Chart}
    {t t' : β → Chart} {p p' : β → Line} {q q' : Line}

theorem Solution.reindex (h : Solution e t p q) (he : range e' ⊆ range e) :
    Solution e' t p q where
  call i x := by
    obtain ⟨j,hj⟩ := he (mem_range_self i)
    rw [← hj]
    exact h.call j x
  terminal := h.terminal

theorem same_solve (h : Setup e t) (h' : Setup e' t) (p : β → Line)
    (he : range e = range e') : solve h p = solve h' p := by
  ext x
  by_cases a : Hit (slot e t) x
  · obtain ⟨⟨w,j⟩,y,rfl⟩ := a
    rw [solve_on,((solves h' p).reindex he.le).at_slot]
  by_cases b : Hit (slot e' t) x
  · obtain ⟨⟨w,j⟩,y,rfl⟩ := b
    rw [solve_on,((solves h p).reindex he.ge).at_slot]
  rw [solve_off _ _ a, solve_off _ _ b]

theorem same_change (h : Setup e t) (h' : Setup e' t) (p p' : β → Line) (q : Line)
    (he : range e = range e') : change h p p' q = change h' p p' q := by
  unfold change
  rw [same_solve h h' _ he]

theorem same_copies (S : Line) (b : Chart) (he : range e = range e') :
    range (copies S b e) = range (copies S b e') := by
  ext c
  constructor
  · rintro ⟨⟨n,i⟩,rfl⟩
    obtain ⟨j,hj⟩ := he.le (mem_range_self i)
    exact ⟨(n,j),congrArg (layer S b n).comp hj⟩
  · rintro ⟨⟨n,j⟩,rfl⟩
    obtain ⟨i,hi⟩ := he.ge (mem_range_self j)
    exact ⟨(n,i),congrArg (layer S b n).comp hi⟩

theorem Enlargement.chart_eq {L : Enlargement} {c d d' : Chart}
    (h : L.maps c d) (k : L.maps c d') : d = d' := by
  have e := L.unique h k
  cases d
  cases d'
  cases e
  rfl

theorem Enlargement.same_ranges {L : Enlargement} {f : α → Chart} {g : γ → Chart}
    (hf : ∀ i, L.maps (e i) (f i)) (hg : ∀ j, L.maps (e' j) (g j))
    (a : range e = range e') : range f = range g := by
  ext c
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := a.le (mem_range_self i)
    have h := hg j
    rw [hj] at h
    exact ⟨j,chart_eq h (hf i)⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := a.ge (mem_range_self j)
    have h := hf i
    rw [hi] at h
    exact ⟨i,chart_eq h (hg j)⟩

namespace Record

/-- Two sites with the same profile may index their correction fibers
differently. The terminal names are shared. -/
structure Matches (a : Record α β) (b : Record γ β) : Prop where
  calls : range a.f.E = range b.f.E
  slots : a.f.t = b.f.t
  values : a.p = b.p
  param : a.q = b.q

theorem Matches.initial (f : Frame α β) (g : Frame γ β) (p : β → Line)
    (he : range f.E = range g.E) (ht : f.t = g.t) :
    Matches (start f p) (start g p) := by
  refine ⟨he,ht,rfl,?_⟩
  have hs : ∀ (e : ℕ × α → Chart) (e' : ℕ × γ → Chart) (t t' : β → Chart)
      (h : Setup e t) (h' : Setup e' t'), range e = range e' → t = t' →
      solve h p = solve h' p := by
    rintro e e' t _ h h' a rfl
    exact same_solve h h' p a
  exact hs _ _ _ _ f.tower.toSetup g.tower.toSetup he ht

variable {a a' : Record α β} {b b' : Record γ β}

theorem Matches.revise (h : Matches a b) (p' : β → Line) :
    Matches (a.assign p') (b.assign p') := by
  refine ⟨h.calls,h.slots,rfl,?_⟩
  have hc : ∀ (e : ℕ × α → Chart) (e' : ℕ × γ → Chart) (t t' : β → Chart)
      (u : Setup e t) (v : Setup e' t'), range e = range e' → t = t' →
      change u a.p p' a.q = change v b.p p' b.q := by
    rintro e e' t _ u v k rfl
    rw [h.values,h.param]
    exact same_change u v _ _ _ k
  exact hc _ _ _ _ a.f.tower.toSetup b.f.tower.toSetup h.calls h.slots

theorem Matches.enlarge (h : Matches a b) {L : Enlargement}
    (ha : Lift a a' L) (hb : Lift b b' L) : Matches a' b' where
  calls := Enlargement.same_ranges ha.calls hb.calls h.calls
  slots := by
    funext j
    have hj := ha.slots j
    rw [h.slots] at hj
    exact Enlargement.chart_eq hj (hb.slots j)
  values := by
    funext j
    have hj := ha.entries j
    rw [h.values] at hj
    exact DFunLike.ext _ _ (congrFun (L.unique hj (hb.entries j)))
  param := by
    have hv := ha.param
    rw [h.param] at hv
    exact DFunLike.ext _ _ (congrFun (L.unique hv hb.param))

end Record

/-- A uniform bound relative to the signed integral centers gives
the local finiteness needed in the interior support argument. -/
theorem Access.site_finite {T : Set (ℤ × Bool)} {I : T → Chart} (R : ℝ)
    (h : ∀ i x, |I i x - (i.val.1 : ℝ)| ≤ R) :
    LocallyFinite (fun i => range (I i)) := by
  intro x
  let a := ⌊x-R-1⌋
  let b := ⌈x+R+1⌉
  have ha : (a:ℝ) ≤ x-R-1 := Int.floor_le _
  have hb : x+R+1 ≤ (b:ℝ) := Int.le_ceil _
  have hf : ((Subtype.val : T → ℤ × Bool) ⁻¹' (Icc a b ×ˢ univ)).Finite :=
    ((finite_Icc a b).prod (finite_univ (α := Bool))).preimage Subtype.val_injective.injOn
  refine ⟨Ioo (x-1) (x+1),Ioo_mem_nhds (by linarith) (by linarith),hf.subset ?_⟩
  rintro i ⟨_,⟨y,rfl⟩,hl,hr⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h i y)
  refine ⟨⟨?_,?_⟩,mem_univ _⟩
  · exact_mod_cast (show (a:ℝ) ≤ i.val.1 by linarith)
  · exact_mod_cast (show (i.val.1:ℝ) ≤ b by linarith)

end
end K2180.Recursion

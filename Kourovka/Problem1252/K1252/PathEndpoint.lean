import K1252.PathWord

/-! A generic analytic path meeting any prescribed open cylinder of right orders. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace K1252.Path

variable {D ι : Type} [LinearOrder D]

private theorem exists_open {I O : Type} [TopologicalSpace O] {F : Filter I} [F.NeBot]
    {f : I → ℝ → O} {y : O} {p : ℝ}
    (ht : Tendsto (fun q : I × ℝ => f q.1 q.2) (F ×ˢ 𝓝 p) (𝓝 y))
    {bad : Set O} (ho : IsOpen bad) (hb : y ∈ bad) :
    ∃ j U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, f j x ∈ bad := by
  obtain ⟨V,hV,S,hS,hsub⟩ := Filter.mem_prod_iff.mp (ht (ho.mem_nhds hb))
  obtain ⟨j,hj⟩ := Filter.nonempty_of_mem hV
  obtain ⟨U,hU,hopen,hx⟩ := mem_nhds_iff.mp hS
  refine ⟨j,U,hopen,⟨_,hx⟩,fun p hp => ?_⟩
  exact hsub (show (j,p) ∈ V ×ˢ S from ⟨hj,hU hp⟩)

theorem Coordinates.endpoint [Fintype ι] (u : Coordinates D) (hn : 1 < Fintype.card ι)
    {ρ : FreeGroup ι → D → D} (h : ChainAction ρ) {x : D}
    (hf : ∀ w, w ≠ 1 → ρ w x ≠ x)
    {bad : Set (FreeGroup ι → Bool)} (ho : IsOpen bad) (hb : chainSign ρ x ∈ bad) :
    ∃ (A : Curve ι) (U : Set ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, signAt (path A.ctrl 1) p ∈ bad := by
  classical
  obtain ⟨A,ha⟩ := approximate_net hn u.mono (φ := fun i => ρ (FreeGroup.of i))
    (fun _ => h.inc _)
  have ht := u.signs (I := Stage D × ℝ)
    (F := (atTop : Filter (Stage D)) ×ˢ 𝓝 (u.val x)) (p := Prod.snd)
    (A := fun q => A q.1) h (fun i y => (ha i y).comp tendsto_fst) tendsto_snd hf
  obtain ⟨j,U,hU⟩ := exists_open (f := fun j p => signAt (path (A j).ctrl 1) p) ht ho hb
  exact ⟨A j,U,hU⟩

theorem rational_coordinates (D : Type) [LinearOrder D] [Countable D] [DenselyOrdered D]
    [NoMinOrder D] [NoMaxOrder D] [Nonempty D] : Nonempty (Coordinates D) := by
  obtain ⟨e⟩ := Order.iso_of_countable_dense D ℚ
  refine ⟨⟨fun d => (e d : ℝ), ?_, ?_⟩⟩
  · intro a b ha
    change (e a : ℝ) < (e b : ℝ)
    exact_mod_cast e.strictMono ha
  · intro x y h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact ⟨e.symm q,by simpa using hq,by simpa using hq'⟩

section Regular

variable [LinearOrder (FreeGroup ι)] [MulRightMono (FreeGroup ι)]

def thick (w : FreeGroup ι) (v : FreeGroup ι ×ₗ ℚ) : FreeGroup ι ×ₗ ℚ :=
  toLex ((ofLex v).1 * w,(ofLex v).2)

theorem thick_action : ChainAction (thick (ι := ι)) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [thick]
  · intro u v x
    simp [thick,mul_assoc]
  · intro g x y hxy
    change toLex ((ofLex x).1 * g,(ofLex x).2) < toLex ((ofLex y).1 * g,(ofLex y).2)
    rw [Prod.Lex.toLex_lt_toLex]
    have h := Prod.Lex.toLex_lt_toLex.mp
      (show toLex (ofLex x) < toLex (ofLex y) from hxy)
    rcases h with h|⟨h,h'⟩
    · exact Or.inl (mul_lt_mul_left h _)
    · exact Or.inr ⟨congrArg (· * g) h,h'⟩

/-- Every open neighborhood of a right order is realized on a nonempty open interval
at time one, by an analytic curve satisfying generic graph avoidance at all times. -/
theorem endpoint [Fintype ι] (hn : 1 < Fintype.card ι)
    {bad : Set (FreeGroup ι → Bool)} (ho : IsOpen bad)
    (hb : (fun w : FreeGroup ι => decide (1 < w)) ∈ bad) :
    ∃ (A : Curve ι) (U : Set ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, signAt (path A.ctrl 1) p ∈ bad := by
  letI : Countable (FreeGroup ι ×ₗ ℚ) := ofLex.injective.countable
  obtain ⟨u⟩ := rational_coordinates (FreeGroup ι ×ₗ ℚ)
  let x : FreeGroup ι ×ₗ ℚ := toLex (1,0)
  refine u.endpoint hn thick_action (x := x) ?_ ho ?_
  · intro w hw he
    exact hw (by simpa [x,thick] using congrArg (fun q => (ofLex q).1) he)
  · have he : chainSign thick x = fun w : FreeGroup ι => decide (1 < w) := by
      funext w
      simp [chainSign,thick,x,Prod.Lex.toLex_lt_toLex]
    rw [he]
    exact hb

end Regular

end K1252.Path


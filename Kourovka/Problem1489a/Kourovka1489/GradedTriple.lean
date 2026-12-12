import Kourovka1489.Jacobi

/-!
# Three directions in the variation argument

Only the directions X, Y, X+Y are needed. For even n, the two endpoints in
the Jacobi expansion of [v,[Y,X,...,X]] have the same sign. The middle terms
can be discarded modulo the terminal X-line. This gives a contradiction if
the three initial kernel vectors all have proper image in the last plane.
-/

namespace Kourovka1489.Graded.Triple

open Jacobi

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

theorem left_action (v X Y : L) (n : ℕ) :
    ⁅v,chain X Y (n+1)⁆ = ⁅⁅v,chain X Y n⁆,X⁆ - ⁅⁅v,X⁆,chain X Y n⁆ := by
  rw [chain, leibniz_lie, sub_eq_add_neg, lie_skew]

theorem on_kernel {v X : L} (hv : ⁅v,X⁆ = 0) (Y : L) (n : ℕ) :
    ⁅v,chain X Y n⁆ = chain X ⁅v,Y⁆ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [left_action, ih, hv, zero_lie, sub_zero, chain]

/-- Retain the last insertion and discard all earlier insertions modulo S. -/
theorem last_insertion (S : Submodule F L) (v X Y : L) (n : ℕ)
    (h : ∀ k < n, ⁅⁅chain X v k, chain X Y (n-1-k)⁆,X⁆ ∈ S) :
    ⁅v,chain X Y n⁆ - (-1 : F)^n • ⁅chain X v n,Y⁆ ∈ S := by
  induction n generalizing v with
  | zero => simp [chain]
  | succ n ih =>
    have h0 : ⁅⁅v,chain X Y n⁆,X⁆ ∈ S := by simpa [chain] using h 0 (Nat.succ_pos n)
    have h1 := ih ⁅v,X⁆ (by
      intro k hk
      have e := h (k+1) (by omega)
      rw [chain_succ, show n+1-1-(k+1) = n-1-k by omega] at e
      exact e)
    rw [left_action, chain_succ X v n, pow_succ, mul_neg_one, neg_smul]
    convert S.sub_mem h0 h1 using 1
    abel

theorem normalize {U A : Submodule F L} {X Y u : L}
    (hr : Module.finrank F A = 1) (hu : u ∈ U) (hux : ⁅u,X⁆ = 0) (huy : ⁅u,Y⁆ ≠ 0)
    (hx : ∃ v ∈ U, ⁅v,X⁆ ≠ 0)
    (hbr : ∀ v ∈ U, ⁅v,X⁆ ∈ A ∧ ⁅v,Y⁆ ∈ A) :
    ∃ v ∈ U, ⁅v,Y⁆ = 0 ∧ ⁅v,X⁆ = -⁅u,Y⁆ := by
  obtain ⟨v,hv,hvx⟩ := hx
  have h₁ := eq_span_singleton_of_mem_of_finrank_eq_one hr (hbr v hv).1 hvx
  have h₂ := eq_span_singleton_of_mem_of_finrank_eq_one hr (hbr u hu).2 huy
  have h₃ := A.neg_mem (hbr u hu).2
  rw [h₁] at h₃
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h₃
  have h₄ := A.neg_mem (hbr (c • v) (U.smul_mem c hv)).2
  rw [h₂] at h₄
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp h₄
  refine ⟨c • v + d • u, U.add_mem (U.smul_mem c hv) (U.smul_mem d hu), ?_, ?_⟩
  · rw [add_lie, smul_lie d, hd, add_neg_cancel]
  · rw [add_lie, smul_lie, smul_lie, hux, smul_zero, add_zero, hc]

/-- The two diagonals of a plane are distinct when the characteristic is odd. -/
theorem diagonals {a b : L} (h2 : (2:F) ≠ 0)
    (ha : a ≠ 0) (hb : b ∉ Submodule.span F {a}) :
    a - b ∉ Submodule.span F {a+b} := by
  intro h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  rw [smul_add] at hc
  have hz : c • a - a = 0 := by
    apply Submodule.disjoint_def.mp (Submodule.disjoint_span_singleton_of_notMem hb)
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
        (Submodule.mem_span_singleton_self _)
    · have he : c • a - a = -b - c • b := by
        calc
          _ = c • a + c • b - a - c • b := by abel
          _ = _ := by rw [hc]; abel
      rw [he]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
  have hc' : c = 1 := by
    have e : (c-1) • a = 0 := by rw [sub_smul, one_smul, hz]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right ha)
  rw [hc', one_smul, one_smul, sub_eq_add_neg] at hc
  have he := add_left_cancel hc
  have he₁ : (2:F) • b = 0 := by
    rw [two_smul]
    exact (congrArg (b + ·) he).trans (add_neg_cancel b)
  have hzero := (smul_eq_zero.mp he₁).resolve_left h2
  exact hb (by rw [hzero]; exact Submodule.zero_mem _)

variable [Module.Finite F L]

theorem plane_cases {S V : Submodule F L} {a : L}
    (hV : Module.finrank F V = 2) (hS : S ≤ V) (ha : a ∈ S) (ha0 : a ≠ 0) :
    V ≤ S ∨ S = Submodule.span F {a} := by
  by_cases h : V ≤ S
  · exact Or.inl h
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hS h)
  right
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem a S).mpr ha)
  rw [finrank_span_singleton ha0]
  omega

/-- Testing three kernel vectors suffices to obtain a surjective evaluation. -/
theorem plane_test {T V : Submodule F L} {u v w a b : L}
    (h2 : (2:F) ≠ 0) (hV : Module.finrank F V = 2)
    (hv : T.map (bracketMap F v) ≤ V)
    (hz : T.map (bracketMap F (u+v)) ≤ V)
    (ha : a ≠ 0) (hb : b ∉ Submodule.span F {a})
    (hw : w ∈ T) (huw : ⁅u,w⁆ = a) (hvw : ⁅v,w⁆ + b ∈ Submodule.span F {a})
    (hy : b ∈ T.map (bracketMap F v))
    (hs : a+b ∈ T.map (bracketMap F (u+v))) :
    V ≤ T.map (bracketMap F v) ∨
      V ≤ T.map (bracketMap F (u+v)) := by
  have hb0 : b ≠ 0 := fun h => hb (by rw [h]; exact Submodule.zero_mem _)
  have hs0 : a+b ≠ 0 := by
    intro h
    exact hb (Submodule.mem_span_singleton.mpr
      ⟨-1,by rw [neg_one_smul]; exact (eq_neg_of_add_eq_zero_right h).symm⟩)
  rcases plane_cases hV hv hy hb0 with h | h
  · exact Or.inl h
  rcases plane_cases hV hz hs hs0 with h' | h'
  · exact Or.inr h'
  have hvw' : ⁅v,w⁆ + b = 0 := by
    apply Submodule.disjoint_def.mp (Submodule.disjoint_span_singleton_of_notMem hb) _ hvw
    rw [← h]
    exact Submodule.add_mem _ ⟨w,hw,rfl⟩ hy
  exfalso
  apply diagonals h2 ha hb
  rw [← h']
  exact ⟨w,hw,show ⁅u+v,w⁆ = a-b by
    rw [add_lie, huw, eq_neg_of_add_eq_zero_left hvw', sub_eq_add_neg]⟩

end Kourovka1489.Graded.Triple

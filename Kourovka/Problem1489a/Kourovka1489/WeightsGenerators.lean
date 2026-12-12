import Kourovka1489.WeightsPropagation

/-!
# Choosing the same two generators throughout a run

Rank at most two in degree one and at most one in degree three permit
a spanning pair X,Y with [X,Y,Y] = 0. This choice works simultaneously
for every gap in the run, by the common-kernel calculation.
-/

namespace Kourovka1489.Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {W : ℕ → Submodule F L} {X Y z : L} {i q N : ℕ}

structure Generators (W : ℕ → Submodule F L) (X Y : L) : Prop where
  x : X ∈ W 1
  y : Y ∈ W 1
  spans : ∀ z ∈ W 1, ∃ c d : F, c • X + d • Y = z

theorem exists_generators [Module.Finite F (W 1)] (hdim : Module.finrank F (W 1) ≤ 2) :
    ∃ X Y : L, Generators W X Y := by
  by_cases he : Module.finrank F (W 1) = 2
  · let B := Module.finBasisOfFinrankEq F (W 1) he
    refine ⟨B 0, B 1, (B 0).property, (B 1).property, ?_⟩
    intro z hz
    have h := B.sum_repr (⟨z,hz⟩ : W 1)
    rw [Fin.sum_univ_two] at h
    exact ⟨B.repr ⟨z,hz⟩ 0,B.repr ⟨z,hz⟩ 1,congrArg (fun v : W 1 => (v:L)) h⟩
  by_cases hn : ∃ X ∈ W 1, X ≠ 0
  · obtain ⟨x,hx,hne⟩ := hn
    refine ⟨x,0,hx,(W 1).zero_mem,?_⟩
    intro z hz
    obtain ⟨c,hc⟩ := multiple (by omega : Module.finrank F (W 1) ≤ 1) hz hx hne
    exact ⟨c,0,by simp [hc]⟩
  · push Not at hn
    exact ⟨0,0,(W 1).zero_mem,(W 1).zero_mem,fun z hz => ⟨0,0,by simp [hn z hz]⟩⟩

theorem exists_generators_rel [Module.Finite F (W 1)] [Module.Finite F (W 3)]
    (h : Homogeneous W) (h₁ : Module.finrank F (W 1) ≤ 2) (h₃ : Module.finrank F (W 3) ≤ 1) :
    ∃ X Y : L, Generators W X Y ∧ ⁅⁅X,Y⁆,Y⁆ = 0 := by
  obtain ⟨X,Y,P⟩ := exists_generators h₁
  by_cases hz : ⁅⁅X,Y⁆,X⁆ = 0
  · refine ⟨Y,X,⟨P.y,P.x,?_⟩,?_⟩
    · intro z hm
      obtain ⟨c,d,hcd⟩ := P.spans z hm
      exact ⟨d,c,by rw [add_comm,hcd]⟩
    · rw [← lie_skew Y X, neg_lie, hz, neg_zero]
  obtain ⟨c,hc⟩ := multiple h₃ (h (h P.x P.y) P.y) (h (h P.x P.y) P.x) hz
  refine ⟨X,Y-c • X,⟨P.x,(W 1).sub_mem P.y ((W 1).smul_mem _ P.x),?_⟩,?_⟩
  · intro z hm
    obtain ⟨r,s,hrs⟩ := P.spans z hm
    refine ⟨r+s*c,s,?_⟩
    rw [add_smul, smul_sub, smul_smul, ← hrs]
    abel
  · have he : ⁅X,Y-c • X⁆ = ⁅X,Y⁆ := by
      rw [lie_sub, lie_smul, lie_self, smul_zero, sub_zero]
    rw [he, lie_sub, lie_smul, hc, sub_self]

namespace Generators

theorem detect (P : Generators W X Y) (he : ∃ x ∈ W 1, ⁅z,x⁆ ≠ 0) :
    ⁅z,X⁆ ≠ 0 ∨ ⁅z,Y⁆ ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := he
  obtain ⟨r,s,hrs⟩ := P.spans x hx
  by_contra! h
  exact hn (by rw [← hrs, lie_add, lie_smul, lie_smul, h.1, h.2, smul_zero, smul_zero, add_zero])

theorem incoming (P : Generators W X Y)
    (hlarge : 2 ≤ Module.finrank F (W i))
    (hcov : ∀ v ∈ W (i-1), v ≠ 0 → ∀ w ∈ W i, ∃ x ∈ W 1, ⁅v,x⁆ = w) :
    Incoming W X Y i := by
  refine ⟨hlarge,?_⟩
  intro v hv hv₀ w hw
  obtain ⟨x,hx,hvx⟩ := hcov v hv hv₀ w hw
  obtain ⟨r,s,hrs⟩ := P.spans x hx
  exact ⟨r,s,by rw [← hvx, ← hrs, lie_add, lie_smul, lie_smul]⟩

theorem broad (P : Generators W X Y) (d : Incoming W X Y i)
    (hdet : ∀ v ∈ W i, v ≠ 0 → ∃ x ∈ W 1, ⁅v,x⁆ ≠ 0) : Broad W X Y i :=
  ⟨d.large, d.cover, fun v hv hne => P.detect (hdet v hv hne)⟩

theorem thin [∀ j, Module.Finite F (W j)] (P : Generators W X Y)
    (h : Homogeneous W) (hn : 1 ≤ N)
    (hline : ∀ q ≤ N, Module.finrank F (W (i+1+q)) ≤ 1)
    (hact : ∀ q < N, ∃ v ∈ W (i+1+q), ∃ x ∈ W 1, ⁅v,x⁆ ≠ 0) :
    Thin W X Y N i := by
  refine ⟨hline,?_,?_⟩
  · intro q hq
    rcases hq.eq_or_lt with he | hl
    · subst q
      obtain ⟨v,hv,x,hx,hne⟩ := hact (N-1) (by omega)
      have hh := h hv hx
      rw [show i+1+(N-1)+1 = i+1+N by omega] at hh
      exact ⟨_,hh,hne⟩
    · obtain ⟨v,hv,x,_,hne⟩ := hact q hl
      exact ⟨v,hv,fun he => hne (by rw [he, zero_lie])⟩
  · intro q hq z hz hz₀
    obtain ⟨v,hv,x,hx,hne⟩ := hact q hq
    obtain ⟨c,hc⟩ := multiple (hline _ hq.le) hv hz hz₀
    apply P.detect
    refine ⟨x,hx,?_⟩
    intro he
    exact hne (by rw [hc, smul_lie, he, smul_zero])

end Generators

end Kourovka1489.Weights

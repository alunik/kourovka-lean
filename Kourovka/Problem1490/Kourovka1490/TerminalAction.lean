import Kourovka1490.TerminalWalk

/-!
# Incompatibility of the terminal directions with a fixed power map

It suffices to transfer relations involving a single starting vector and
three directions. No extension of a partially defined linear map is needed.
-/

namespace Kourovka1490.Terminal

open Diamond

variable {L F : Type*} [LieRing L] [Field F] [LieAlgebra F L]
  {X Y w z : L} {s p r : ℕ} {W : ℕ → Submodule F L} {t u v : F}

def Preserves (W : ℕ → Submodule F L) (X Y : L) (p s : ℕ) (t u v : F) : Prop :=
  ∀ w ∈ W s, ∀ a b c : F,
    a • ⁅w,X+t • Y⁆ + b • ⁅w,X+u • Y⁆ + c • ⁅w,X+v • Y⁆ = 0 →
    a • E (X+t • Y) w p + b • E (X+u • Y) w p + c • E (X+v • Y) w p = 0

lemma Run.done (R : Run W X Y p r) (he : s+p = r) (hw : w ∈ W s) (t : F) :
    E (X+t • Y) w (p-1) ∈ W (r-1) := by
  have hr := R.hr
  have hp := R.hp
  rw [show r-1=s+(p-1) by omega]
  exact e_mem R.g (R.q.shear t).fst (by omega) hw _

lemma last_step (X Y w : L) (t : F) (hp : 0 < p) :
    E (X+t • Y) w p = ⁅E (X+t • Y) w (p-1),X+t • Y⁆ := by
  rw [← E_step, Nat.sub_add_cancel hp]

variable [Module.Finite F L]

lemma Run.line_case (R : Run W X Y p r) (he : s+p = r) (hs : s+1 ≠ p)
    (hw : w ∈ W s) (htu : t ≠ u) (ht : E (X+t • Y) w (p-1) ≠ 0)
    (hu : E (X+u • Y) w (p-1) ≠ 0) (h : Preserves W X Y p s t u v) : False := by
  have hp := R.hp
  have hr := R.hr
  have d : Module.finrank F (W (s+1)) = 1 := by
    by_cases hsp : s+1 < p
    · exact R.start.pattern.lines _ (by omega) (by omega)
    · exact R.lines _ (by omega) (by omega)
  have h0 : ⁅w,X+t • Y⁆ ≠ 0 := by
    apply e_nonzero (X := X+t • Y) (i := p-2)
    rw [← e_succ,show p-2+1=p-1 by omega]
    exact ht
  obtain ⟨b,hb⟩ := line d (R.g.step s (by omega) _ hw _ (R.q.shear t).fst) h0
    (R.g.step s (by omega) _ hw _ (R.q.shear u).fst)
  have rel := h w hw b (-1) 0 (by rw [hb,neg_one_smul,add_neg_cancel,zero_smul,add_zero])
  rw [neg_one_smul,zero_smul,add_zero,last_step X Y w t (by omega : 0 < p),
      last_step X Y w u (by omega : 0 < p)] at rel
  have hl := R.done he hw u
  obtain ⟨c,hc⟩ := line (R.lines (r-1) (by omega) (by omega)) hl hu (R.done he hw t)
  rw [← hc,smul_lie,lie_add,lie_smul,lie_add,lie_smul] at rel
  have eq : b*c-1 = 0 ∧ b*c*t-u = 0 := by
    apply pair_zero (R.terminal hl hu) R.final
    convert rel using 1
    module
  exact htu (by linear_combination eq.2 - t*eq.1)

variable [CharP F p]

lemma Run.special_values (R : Run W X Y p r) (he : s+p = r) (hs : s+1 = p) :
    ∃ z ∈ W (r-1), z ≠ 0 ∧ ∃ f : F → F, Function.Injective f ∧
      ∀ t, E (X+t • Y) (E X Y (s-1)) p = f t • ⁅z,X+t • Y⁆ := by
  have hp := R.hp
  have hr := R.hr
  have d := R.lines (p+1) (by omega) (by omega)
  obtain ⟨a,ha,ha0⟩ := gen_line d
  choose f hf using fun t => line d ha ha0 (R.power_mem t)
  have hinj : Function.Injective f := by
    intro t u e
    apply R.power_inj
    change E (X+t • Y) Y p = E (X+u • Y) Y p
    rw [← hf,← hf,e]
  have hk (j : ℕ) (hj : p+1 ≤ j) (hj' : j < p+1+(p-3)) : Kill W Y j :=
    R.special (by omega) (by omega) (by omega)
  have hz := e_mem R.g R.q.fst (by omega : 0 < p+1) ha (p-3)
  rw [show p+1+(p-3)=r-1 by omega] at hz
  have h0 := R.walk (by omega : p < p+1) (by omega : p+1+(p-3) < r) hk ha ha0
  refine ⟨_,hz,h0,f,hinj,?_⟩
  intro t
  rw [last_step _ _ _ _ (by omega : 0 < p),show p-1 = p+1-s+(p-3) by omega,
    e_add, R.fix_input (by omega : 2 ≤ s) (by omega),← hf t,e_smul,
    R.walk_eq (by omega : p < p+1) hk ha t,smul_lie]

lemma Run.plane_case (R : Run W X Y p r) (he : s+p = r) (hs : s+1 = p)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (h : Preserves W X Y p s t u v) : False := by
  have hp := R.hp
  obtain ⟨z,hz,hz0,f,hf,hval⟩ := R.special_values he hs
  have hw := R.g.mem_E R.q (s-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hw
  have e := h _ hw (u-v) (v-t) (t-u) (by
    simp only [lie_add,lie_smul]
    module)
  rw [hval t,hval u,hval v] at e
  simp only [lie_add,lie_smul] at e
  have eq : (u-v)*f t + (v-t)*f u + (t-u)*f v = 0 ∧
      (u-v)*t*f t + (v-t)*u*f u + (t-u)*v*f v = 0 := by
    apply pair_zero (R.terminal hz hz0) R.final
    convert e using 1
    module
  have e' : (u-v)*(t-v)*(f t-f u) = 0 := by linear_combination eq.2 - v*eq.1
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr htv))
    (sub_ne_zero.mpr (hf.ne htu)) e'

/-- The length-p action cannot preserve all three-term relations in
three distinct normalized directions outside a set of size at most three. -/
theorem Run.obstruction (R : Run W X Y p r) (he : s+p = r) :
    ∃ B : Finset F, B.card ≤ 3 ∧ ∀ t u v : F, t ≠ u → t ≠ v → u ≠ v →
      t ∉ B → u ∉ B → v ∉ B → ¬ Preserves W X Y p s t u v := by
  obtain ⟨w,hw,B,hB,hgood⟩ := R.good he
  refine ⟨B,hB,?_⟩
  intro t u v htu htv huv ht hu _ h
  by_cases hs : s+1 = p
  · exact R.plane_case he hs htu htv huv h
  · exact R.line_case he hs hw htu (hgood _ ht) (hgood _ hu) h

#print axioms Run.obstruction
end Kourovka1490.Terminal

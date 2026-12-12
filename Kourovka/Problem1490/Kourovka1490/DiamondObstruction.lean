import Kourovka1490.DiamondGrades

/-! # The nondegenerate case at the first double -/

namespace Kourovka1490.Diamond

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
  {W : ℕ → Submodule F L} {X Y : L} {n : ℕ}

lemma Adapted.shear (a : Adapted W n X Y) (s : F) : Adapted W n (X+s • Y) Y := by
  refine ⟨a.pattern, a.pair.shear s, shear_quiet a.quiet s, ?_⟩
  intro i hi hi'
  rw [Diamond.shear a.quiet s i hi']
  exact a.ne i hi hi'

lemma Adapted.f_mem (a : Adapted W n X Y) : ⁅⁅E X Y n,Y⁆,X⁆ ∈ W (n+3) :=
  a.pattern.grades.step (n+2) (by omega) _ a.out.snd X a.pair.fst

lemma Adapted.norm [Module.Finite F L] (a : Adapted W n X Y)
    (hd : Detects W (n+2)) (dl : Module.finrank F (W (n+3)) = 1)
    {t : F} (ht : t+1 ≠ 0) (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆) :
    ∃ s : F, E (X+s • Y) Y (n+2) = 0 := by
  obtain ⟨c,hc⟩ := line dl a.f_mem (a.f_ne hd) (a.pattern.grades.mem_E a.pair (n+2))
  have hn := a.pattern.large
  refine ⟨-c/(t+1),?_⟩
  rw [shear_last a.quiet (by omega) hay, div_mul_cancel₀ _ ht, neg_smul, hc, add_neg_cancel]

lemma Adapted.fXX_ne [Module.Finite F L] (a : Adapted W n X Y)
    (hd : Detects W (n+2)) (dl : Module.finrank F (W (n+3)) = 1)
    (dl' : Module.finrank F (W (n+4)) = 1) (dl'' : 0 < Module.finrank F (W (n+5)))
    {t : F} (ht : 2*t ≠ 0) (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆)
    (hax : E X Y (n+2) = 0) :
    ⁅⁅⁅⁅E X Y n,Y⁆,X⁆,X⁆,X⁆ ≠ 0 := by
  have hn := a.pattern.large
  have hx := a.pattern.grades.advance a.pair (by omega : 0 < n+3) dl
    (by rw [dl']; decide : 0 < Module.finrank F (W (n+4)))
    a.f_mem (a.f_ne hd) (fY F a.quiet (by omega))
  exact a.pattern.grades.advance a.pair (by omega : 0 < n+4) dl' dl''
    (a.pattern.grades.step (n+3) (by omega) _ a.f_mem X a.pair.fst) hx
    (fXY a.quiet (by omega) ht hay hax)

lemma slope_eq (F : Type*) [Field F] (hn : n % 2 = 1) :
    2 * (((n+1)/2:ℕ):F) = ((n+2:ℕ):F) - 1 := by
  have e : 2*((n+1)/2)+1 = n+2 := by omega
  have h : ((2*((n+1)/2)+1:ℕ):F) = ((n+2:ℕ):F) := congrArg Nat.cast e
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  exact eq_sub_of_add_eq h

variable {p : ℕ} [CharP F p]

lemma Adapted.congruence [Module.Finite F L] (a : Adapted W n X Y)
    (hp : n+2 < 2*p) (hp2 : 2 < p) (hd : Detects W (n+2))
    (dl : Module.finrank F (W (n+3)) = 1)
    (dl' : Module.finrank F (W (n+4)) = 1) (dl'' : 0 < Module.finrank F (W (n+5))) :
    p ∣ n+2 ∨ p ∣ n+3 := by
  have hn := a.pattern.large
  obtain ⟨ho,hay⟩ := middle F a.quiet a.b_ne
  let t : F := (((n+1)/2:ℕ):F)
  have he : 2*t = ((n+2:ℕ):F)-1 := slope_eq F ho
  have ht : 2*t ≠ 0 := by
    have h2 : ((2:ℕ):F) ≠ 0 :=
      fun h => Nat.not_dvd_of_pos_of_lt (by omega) hp2 ((CharP.cast_eq_zero_iff F p 2).mp h)
    exact mul_ne_zero (by simpa only [Nat.cast_ofNat] using h2)
      (slope_ne F (by omega : 1 < n) hp)
  by_cases ht' : t+1 = 0
  · right
    apply (CharP.cast_eq_zero_iff F p _).mp
    rw [Nat.cast_succ]
    linear_combination 2 * ht' - he
  left
  obtain ⟨s,hs⟩ := a.norm hd dl ht' hay
  have hays : ⁅E (X+s • Y) Y (n+1),Y⁆ = t • ⁅⁅E (X+s • Y) Y n,Y⁆,X+s • Y⁆ := by
    rw [shear_ay a.quiet (by omega), shear_f a.quiet (by omega)]
    exact hay
  have b := a.shear s
  have h := last_obstruction b.quiet he hays hs (b.fXX_ne hd dl dl' dl'' ht hays hs)
  exact (CharP.cast_eq_zero_iff F p _).mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ht')).resolve_right ht)

lemma one_multiple {p j : ℕ} (hj : 0 < j) (hlt : j < 2*p) (h : p ∣ j) : j = p := by
  obtain ⟨d,rfl⟩ := h
  have hd : d < 2 := by
    by_contra! he
    have h' := Nat.mul_le_mul_left p he
    omega
  interval_cases d
  · simp at hj
  · simp

/-- The finite-dimensional congruence calculation. Its hypotheses concern
only the first double and the next three nonzero grades. -/
theorem Pattern.alternatives [Module.Finite F L] (P : Pattern W n) (hp : n+2 < 2*p) (hp2 : 2 < p)
    (hd : Detects W (n+2)) (dl : Module.finrank F (W (n+3)) = 1)
    (dl' : Module.finrank F (W (n+4)) = 1) (dl'' : 0 < Module.finrank F (W (n+5))) :
    n+2 = p ∨ n+3 = 2*p := by
  obtain ⟨X,Y,a⟩ := P.exists_adapted hp
  have ho := (middle F a.quiet a.b_ne).1
  rcases a.congruence hp hp2 hd dl dl' dl'' with h | h
  · exact Or.inl (one_multiple (by omega) hp h)
  · right
    by_contra he
    have h' := one_multiple (by omega) (by omega : n+3 < 2*p) h
    have h2 : ((2:ℕ):F) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (by omega) hp2 ((CharP.cast_eq_zero_iff F p 2).mp e)
    have hv : (((n+1)/2 + 1:ℕ):F) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (by omega) (show (n+1)/2+1 < p by omega)
        ((CharP.cast_eq_zero_iff F p _).mp e)
    apply mul_ne_zero h2 hv
    rw [← Nat.cast_mul, CharP.cast_eq_zero_iff F p, show 2*((n+1)/2+1) = p by omega]

end Kourovka1490.Diamond

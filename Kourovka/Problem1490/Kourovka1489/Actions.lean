import Mathlib

/-!
# Coefficient obstructions for repeated gaps

The inputs are linear evaluations of the indicated action tables on a
homogeneous piece. The arguments start at those tables and use an upper
bound on the dimension to derive the necessary linear dependencies.
-/

namespace Kourovka1489.Actions

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A coordinate detects one vector and vanishes on two others.
A nonzero evaluation of the second vector forces proportionality. -/
theorem proportional (hdim : Module.finrank F V ≤ 2)
    (low last : V →ₗ[F] F) (f r k : V)
    (hf : low f ≠ 0) (hr : low r = 0) (hk : low k = 0)
    (hn : last r ≠ 0) : ∃ c : F, k = c • r := by
  have hi : LinearIndependent F ![f,r] := by
    apply linearIndependent_fin2.mpr
    change r ≠ 0 ∧ ∀ a : F, a • r ≠ f
    constructor
    · intro h
      exact hn (by rw [h, map_zero])
    · intro a h
      exact hf (by rw [← h, map_smul, hr, smul_zero])
  have he : Fintype.card (Fin 2) = Module.finrank F V := by
    exact le_antisymm hi.fintype_card_le_finrank (by simpa using hdim)
  have hspan := hi.span_eq_top_of_card_eq_finrank he
  have hrng : Set.range ![f,r] = ({f,r} : Set V) := by
    ext v
    simp [or_comm]
  rw [hrng] at hspan
  have hmem : k ∈ Submodule.span F ({f,r} : Set V) := by rw [hspan]; trivial
  obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp hmem
  have ha : a * low f = 0 := by
    simpa only [map_add, map_smul, hr, smul_zero, add_zero, hk, smul_eq_mul, mul_zero]
      using congrArg low h
  have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_right hf
  exact ⟨b, by simpa [ha'] using h.symm⟩

/-- Three action rows in degree D+2. The functional low witnesses the
smaller weight of the action with only one occurrence of Y. -/
structure DegreeTable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (D C s t : F) where
  low : V →ₗ[F] F
  atA : V →ₗ[F] F
  atU : V →ₗ[F] F
  atV : V →ₗ[F] F
  first : V
  R : V
  K : V
  low_first : low first ≠ 0
  low_R : low R = 0
  low_K : low K = 0
  R_a : atA R = 2*t
  R_u : atU R = -4*t
  R_v : atV R = 2
  K_a : atA K = D-C*t
  K_u : atU K = D*s*t+D-2*s-2*(D-1)*t
  K_v : atV K = D*s-C

/-- Comparison of the two higher-weight rows. -/
theorem DegreeTable.relations {D C s t : F} (T : DegreeTable F V D C s t)
    (hdim : Module.finrank F V ≤ 2) (h₂ : (2:F) ≠ 0)
    (hD : D ≠ 0) (hC : 2*C = (D-1)*(D-2)) :
    s*t = 1 ∧ 4*D-2*s-D*(D-1)*t = 0 := by
  obtain ⟨c,hc⟩ := proportional hdim T.low T.atV T.first T.R T.K
    T.low_first T.low_R T.low_K (by rw [T.R_v]; exact h₂)
  have ha : D - C*t = c*(2*t) := by
    rw [← T.K_a, hc, map_smul, T.R_a, smul_eq_mul]
  have hu : D*s*t+D-2*s-2*(D-1)*t = c*(-4*t) := by
    rw [← T.K_u, hc, map_smul, T.R_u, smul_eq_mul]
  have hv : D*s-C = c*2 := by
    rw [← T.K_v, hc, map_smul, T.R_v, smul_eq_mul]
  have hp : s*t = 1 := by
    have h : D*(s*t-1) = 0 := by linear_combination t * hv - ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD)
  refine ⟨hp, ?_⟩
  linear_combination hu + 2*t*hv - 3*D*hp + t*hC

/-- The contradiction for two successive pairs over any field satisfying
the explicit nonvanishing conditions. -/
theorem no_two_tables {D C s t u : F}
    (hdim : Module.finrank F V ≤ 2) (h₂ : (2:F) ≠ 0)
    (hD : D ≠ 0) (hC : 2*C = (D-1)*(D-2))
    (hΔ : D*(D-1)-2 ≠ 0) (hpos : -D^2+5*D-2 ≠ 0)
    (hneg : (D+1)*(D+2) ≠ 0)
    (T : DegreeTable F V D C s t) (U : DegreeTable F V D C t u) : False := by
  obtain ⟨hp,h⟩ := T.relations hdim h₂ hD hC
  obtain ⟨hp',h'⟩ := U.relations hdim h₂ hD hC
  have ht : t ≠ 0 := by intro ht; simp [ht] at hp
  have hsu : s = u := mul_right_cancel₀ ht (hp.trans (by rw [mul_comm]; exact hp'.symm))
  subst u
  have hst : s = t := by
    have hh : (D*(D-1)-2)*(s-t) = 0 := by linear_combination h - h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hΔ)
  subst t
  have hroot : (s-1)*(s+1) = 0 := by linear_combination hp
  rcases mul_eq_zero.mp hroot with hs | hs
  · rw [sub_eq_zero.mp hs] at h
    exact hpos (by linear_combination h)
  · have hs' : s = -1 := by linear_combination hs
    rw [hs'] at h
    exact hneg (by linear_combination h)

theorem nat_ne_zero_of_lt {p n : ℕ} [CharP F p] (hn : 0 < n) (hlt : n < p) :
    (n:F) ≠ 0 := by
  intro h
  exact (not_le.mpr hlt) (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff F p n).mp h))

/-- A characteristic bound uniform for the two successive tables.
The coefficient C is specified by the twice-binomial identity. -/
theorem no_two_tables_of_large_char {p D : ℕ} [CharP F p]
    (hdim : Module.finrank F V ≤ 2) (hD : 5 ≤ D) (hp : (D+2)^2 < p)
    {C s t u : F} (hC : 2*C = ((D:F)-1)*((D:F)-2))
    (T : DegreeTable F V (D:F) C s t) (U : DegreeTable F V (D:F) C t u) : False := by
  have small : ∀ n : ℕ, 0 < n → n ≤ (D+2)^2 → (n:F) ≠ 0 :=
    fun n hn hlt => nat_ne_zero_of_lt hn (lt_of_le_of_lt hlt hp)
  have h₂ : (2:F) ≠ 0 := by
    simpa using small 2 (by decide) (by nlinarith)
  have hD' : (D:F) ≠ 0 := small D (by omega) (by nlinarith)
  have hp1 : (D:F)+1 ≠ 0 := by
    simpa using small (D+1) (by omega) (by nlinarith)
  have hp2 : (D:F)+2 ≠ 0 := by
    simpa using small (D+2) (by omega) (by nlinarith)
  have hm2 := small (D-2) (by omega) ((Nat.sub_le D 2).trans (by nlinarith))
  rw [Nat.cast_sub (by omega : 2 ≤ D), Nat.cast_ofNat] at hm2
  have hdel : (D:F)*((D:F)-1)-2 ≠ 0 := by
    rw [show (D:F)*((D:F)-1)-2 = ((D:F)-2)*((D:F)+1) by ring]
    exact mul_ne_zero hm2 hp1
  have hval := small (D*(D-5)+2) (by omega) (by
    have hh : D*(D-5) ≤ D*D := Nat.mul_le_mul_left D (Nat.sub_le _ _)
    nlinarith)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hD, Nat.cast_ofNat, Nat.cast_ofNat] at hval
  have hplus : -(D:F)^2 + 5*(D:F) - 2 ≠ 0 := by
    intro hz
    apply hval
    linear_combination -hz
  exact no_two_tables hdim h₂ hD' hC hdel hplus (mul_ne_zero hp1 hp2) T U

/-- The concrete coefficient C used in the action table. -/
theorem no_two_binomial_tables {p D : ℕ} [CharP F p]
    (hdim : Module.finrank F V ≤ 2) (hD : 5 ≤ D) (hp : (D+2)^2 < p)
    {s t u : F}
    (T : DegreeTable F V (D:F) ((D-1).choose 2 : F) s t)
    (U : DegreeTable F V (D:F) ((D-1).choose 2 : F) t u) : False := by
  apply no_two_tables_of_large_char hdim hD hp _ T U
  have hm : 2 * (D-1).choose 2 = (D-1) * (D-2) := by
    rw [Nat.mul_comm]
    simpa [Nat.sub_sub] using Nat.choose_succ_right_eq (D-1) 1
  have h := congrArg (fun n : ℕ => (n:F)) hm
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ D),
    Nat.cast_sub (by omega : 2 ≤ D), Nat.cast_one] using h

/-- Degree-five evaluations at two consecutive root gaps. The names match
the vectors of the repeated-factor calculation. Only the displayed entries
are used. The ambient element S can be tested at any other gap. -/
structure RootTable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    (s t : F) (S : V) where
  P : V
  U : V
  W : V
  atB : V →ₗ[F] F
  atEA : V →ₗ[F] F
  atH : V →ₗ[F] F
  atA : V →ₗ[F] F
  atEB : V →ₗ[F] F
  bP : atB P = 6 - 4*t
  eaP : atEA P = 6*t - 4
  bU : atB U = 0
  eaU : atEA U = 0
  bW : atB W = 0
  eaW : atEA W = 0
  bS : atB S = 0
  eaS : atEA S = 0
  aS : atA S = 0
  hU : atH U = -4*s
  aU : atA U = 2*s
  ebU : atEB U = 2*t
  hW : atH W = 2*t-3*s*t-3
  aW : atA W = -3*s*(t-1)
  ebW : atEB W = 3*(t-1)

section Root

variable {s t u : F} {S : V}

/-- Row proportionality forces the parameters of any two consecutive
root gaps and also annihilates the global element S. -/
theorem RootTable.forced (T : RootTable F V s t S)
    (hdim : Module.finrank F V ≤ 2) (h₂ : (2:F) ≠ 0)
    (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0) (hs : s ≠ 0) (ht : t ≠ 1) :
    S = 0 ∧ t = -1 ∧ 3*s = 1 := by
  have hex : ∃ low : V →ₗ[F] F,
      low T.P ≠ 0 ∧ low T.U = 0 ∧ low T.W = 0 ∧ low S = 0 := by
    by_cases hb : T.atB T.P = 0
    · refine ⟨T.atEA, ?_, T.eaU, T.eaW, T.eaS⟩
      rw [T.bP] at hb
      rw [T.eaP]
      intro he
      have h20 : (2:F)*2*5 = 0 := by linear_combination 6*hb + 4*he
      exact mul_ne_zero (mul_ne_zero h₂ h₂) h₅ h20
    · exact ⟨T.atB, hb, T.bU, T.bW, T.bS⟩
  obtain ⟨low,hP,hU,hW,hS⟩ := hex
  have hnon : T.atA T.U ≠ 0 := by rw [T.aU]; exact mul_ne_zero h₂ hs
  obtain ⟨b,hb⟩ := proportional hdim low T.atA T.P T.U S hP hU hS hnon
  have hz : S = 0 := by
    have he : b * T.atA T.U = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hb, T.aS]
    rw [hb, (mul_eq_zero.mp he).resolve_right hnon, zero_smul]
  obtain ⟨c,hc⟩ := proportional hdim low T.atA T.P T.U T.W hP hU hW hnon
  have ha : -3*s*(t-1) = c*(2*s) := by
    rw [← T.aW, hc, map_smul, T.aU, smul_eq_mul]
  have he : 3*(t-1) = c*(2*t) := by
    rw [← T.ebW, hc, map_smul, T.ebU, smul_eq_mul]
  have hh : 2*t-3*s*t-3 = c*(-4*s) := by
    rw [← T.hW, hc, map_smul, T.hU, smul_eq_mul]
  have ha' : -3*(t-1) = c*2 := by
    apply mul_left_cancel₀ hs
    linear_combination ha
  have ht' : t = -1 := by
    have h : 3*(t-1)*(t+1) = 0 := by linear_combination he - t*ha'
    have ht0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h₃ (sub_ne_zero.mpr ht))
    linear_combination ht0
  rw [ht'] at ha' hh
  have hc' : c = 3 := by
    apply mul_left_cancel₀ h₂
    linear_combination -ha'
  rw [hc'] at hh
  refine ⟨hz,ht',?_⟩
  apply mul_left_cancel₀ h₅
  linear_combination hh

/-- Three successive root gaps would impose incompatible values at the
middle double. -/
theorem no_three_roots (T : RootTable F V s t S) (U : RootTable F V t u S)
    (hdim : Module.finrank F V ≤ 2) (h₂ : (2:F) ≠ 0)
    (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 1) (hu : u ≠ 1) : False := by
  obtain ⟨_,ht',_⟩ := T.forced hdim h₂ h₃ h₅ hs ht
  obtain ⟨_,_,ht''⟩ := U.forced hdim h₂ h₃ h₅ (by rw [ht']; exact neg_ne_zero.mpr one_ne_zero) hu
  have h4 : (2:F)*2 = 0 := by linear_combination 3*ht' - ht''
  exact mul_ne_zero h₂ h₂ h4

end Root

section GapThree

/-- A nonroot gap makes S nonzero, in contradiction to any pair of
consecutive root gaps on the same homogeneous piece. -/
theorem no_pair_with_nonroot {s t b : F} {S : V} (T : RootTable F V s t S)
    (hdim : Module.finrank F V ≤ 2) (h₂ : (2:F) ≠ 0)
    (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 1) (hb : 3*b = 1)
    (eval : V →ₗ[F] F) (he : eval S = (1-3)*(2*b-1)-(2-3)*(1-b)) : False := by
  obtain ⟨hS,_,_⟩ := T.forced hdim h₂ h₃ h₅ hs ht
  rw [hS, map_zero] at he
  have h4 : (2:F)*2 = 0 := by linear_combination -3*he + 5*hb
  exact mul_ne_zero h₂ h₂ h4

/-- Local equations arising from the kernel of the map on symmetric
quadratics. These are the coefficients at the incoming and outgoing double. -/
structure QuadEquations (F : Type*) [Field F] (r s t a b c d A B C D : F) : Prop where
  start₁ : r*(c-3*b) = s*d
  start₂ : r*a+2*s*b+3*t*d = 0
  finish₁ : r*(3*C-B) = -s*D
  finish₂ : r*A+2*s*C+3*t*D = 0

variable {r s t a b c d A B C D : F}

/-- A nondegenerate local matrix excludes a simple factor equal to the
gap kernel. -/
theorem QuadEquations.simple_factor
    (Q : QuadEquations F r s t a b c d A B C D)
    (h₂ : (2:F) ≠ 0) (hdet : a*d-b*c ≠ 0) (hr : r = 0) : s = 0 := by
  by_contra hs
  have h := Q.start₁
  rw [hr, zero_mul] at h
  have hd := (mul_eq_zero.mp h.symm).resolve_left hs
  have h' : 2*s*b = 0 := by simpa [hr,hd] using Q.start₂
  have hb := (mul_eq_zero.mp h').resolve_left (mul_ne_zero h₂ hs)
  exact hdet (by simp [hd, hb])

/-- The adapted form X² − Y². -/
theorem QuadEquations.distinct (Q : QuadEquations F 1 0 (-1) a b c d A B C D) :
    a = 3*d ∧ c = 3*b ∧ A = 3*D ∧ B = 3*C := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination Q.start₂
  · linear_combination Q.start₁
  · linear_combination Q.finish₂
  · linear_combination -Q.finish₁

/-- The adapted form Y² when the gap line is the repeated factor. -/
theorem QuadEquations.root (Q : QuadEquations F 0 0 1 a b c d A B C D)
    (h₃ : (3:F) ≠ 0) : d = 0 ∧ D = 0 := by
  constructor
  · apply mul_left_cancel₀ h₃
    linear_combination Q.start₂
  · apply mul_left_cancel₀ h₃
    linear_combination Q.finish₂

/-- The form X² in the adapted basis X=v and Y=u+t v. Both fixed-basis
matrices are normalized by T(v,u)=1. -/
theorem QuadEquations.nonroot
    (Q : QuadEquations F 1 0 0 0 1 b d 0 1 B D) : b = 3 ∧ 3*B = 1 := by
  constructor
  · linear_combination Q.start₁
  · linear_combination Q.finish₁

theorem no_adjacent_nonroots (h₂ : (2:F) ≠ 0) (h : b = 3) (h' : 3*b = 1) : False := by
  have h8 : (2:F)*2*2 = 0 := by linear_combination h' - 3*h
  exact mul_ne_zero (mul_ne_zero h₂ h₂) h₂ h8

/-- Two consecutive gaps with equal adapted basis and a nonsymmetric
middle matrix cannot satisfy the distinct-factor equations. -/
theorem distinct_slopes (h₂ : (2:F) ≠ 0) (h : b = 3*c) (h' : c = 3*b)
    (hns : b ≠ c) : False := by
  have h4 : 2*2*(b-c) = 0 := by linear_combination h - h'
  exact mul_ne_zero (mul_ne_zero h₂ h₂) (sub_ne_zero.mpr hns) h4

/-- The two slope relations determine every entry up to scale. Fractions
are cleared, so the statement also proves the chosen scale is nonzero. -/
theorem slope_matrix {k l : F} (h₂ : (2:F) ≠ 0)
    (hk : k ≠ 0) (hne : l ≠ k) (hdet : a*d-b*c ≠ 0)
    (hl : d + 2*l*(b+c) + l^2*a = 0)
    (hr : d + 2*k*(b+c) + k^2*a = 0)
    (hg : d+k*b-k*c-k^2*a = 3*(d-k*b+k*c-k^2*a)) :
    a ≠ 0 ∧ 2*b = -k*a ∧ 2*c = -l*a ∧ d = k*l*a := by
  have hsum : 2*(b+c)+(l+k)*a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hl - hr
  have hb : 2*b = -k*a := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₂ h₂) hk)
    linear_combination hg + 2*hr
  have hc : 2*c = -l*a := by linear_combination hsum - hb
  have hd : d = k*l*a := by linear_combination hr - k*hsum
  refine ⟨?_,hb,hc,hd⟩
  intro ha
  rw [ha, mul_zero] at hb
  have hb' := (mul_eq_zero.mp hb).resolve_left h₂
  exact hdet (by simp [ha,hb'])

end GapThree

section Odd

variable {L : Type*} [LieRing L] [LieAlgebra F L]

/-- Right-normed iteration of the operator x ↦ [x,d], so each new d is
added to the right of the existing left-normed commutator. -/
def chain (d x : L) : ℕ → L
  | 0 => x
  | n+1 => ⁅chain d x n, d⁆

theorem chain_smul (d x : L) (a : F) (n : ℕ) :
    chain d (a • x) n = a • chain d x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih, smul_lie, chain]

theorem test_chain {d w : L} (hw : ⁅w,d⁆ = 0) (x : L) (n : ℕ) :
    ⁅w, chain d x n⁆ = chain d ⁅w,x⁆ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, leibniz_lie, hw, lie_zero, add_zero, ih, chain]

/-- Testing a putative relation on a vector commuting with d. -/
theorem test_equation {u v w d e : L} {a b r s : F} {n : ℕ}
    (hw : ⁅w,d⁆ = 0) (hu : ⁅w,u⁆ = a • e) (hv : ⁅w,v⁆ = b • e)
    (hne : chain d e n ≠ 0)
    (h : r • chain d u n + s • chain d v n = 0) :
    r*a+s*b = 0 := by
  have he := congrArg (fun z : L => ⁅w,z⁆) h
  change ⁅w, r • chain d u n + s • chain d v n⁆ = ⁅w,(0:L)⁆ at he
  rw [lie_add, lie_smul, lie_smul, test_chain hw, test_chain hw, hu, hv,
    chain_smul, chain_smul, smul_smul, smul_smul, ← add_smul, lie_zero] at he
  exact (smul_eq_zero.mp he).resolve_right hne

/-- Two nonsingular witness rows force width at least two in any
finite-dimensional homogeneous piece containing the iterated brackets. -/
theorem odd_width {u v w w' d e e' : L} {a b c f : F} {n : ℕ}
    (W : Submodule F L) [Module.Finite F W]
    (hw : ⁅w,d⁆ = 0) (hw' : ⁅w',d⁆ = 0)
    (hu : ⁅w,u⁆ = a • e) (hv : ⁅w,v⁆ = b • e)
    (hu' : ⁅w',u⁆ = c • e') (hv' : ⁅w',v⁆ = f • e')
    (hdet : a*f-b*c ≠ 0) (he : chain d e n ≠ 0) (he' : chain d e' n ≠ 0)
    (hU : chain d u n ∈ W) (hV : chain d v n ∈ W) :
    2 ≤ Module.finrank F W := by
  let U : W := ⟨chain d u n,hU⟩
  let V' : W := ⟨chain d v n,hV⟩
  have hlin : LinearIndependent F ![U,V'] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hh : g 0 • chain d u n + g 1 • chain d v n = 0 :=
      congrArg (fun z : W => (z:L)) hg
    have h := test_equation hw hu hv he hh
    have h' := test_equation hw' hu' hv' he' hh
    fin_cases i
    · change g 0 = 0
      apply mul_left_cancel₀ hdet
      linear_combination f*h - b*h'
    · change g 1 = 0
      apply mul_left_cancel₀ hdet
      linear_combination a*h' - c*h
  simpa using hlin.fintype_card_le_finrank

end Odd

end Kourovka1489.Actions

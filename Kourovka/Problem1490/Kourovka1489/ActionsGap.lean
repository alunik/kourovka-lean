import Mathlib
import Kourovka1489.ActionsExpansion

/-!
# From successive three-gap brackets to the early odd widths

The formulas use a single choice of witness for both factorization types.
A gap starts with the predecessor h of a double, passes through its two
basis vectors and the following singleton e, and ends at the next h.
-/

namespace Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] {u v : L}

structure Gap (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] (u v : L) where
  h : L
  e : L
  nextH : L
  a : F
  b : F
  c : F
  d : F
  r : F
  s : F
  huu : ⁅⁅h,u⁆,u⁆ = a • e
  huv : ⁅⁅h,u⁆,v⁆ = b • e
  hvu : ⁅⁅h,v⁆,u⁆ = c • e
  hvv : ⁅⁅h,v⁆,v⁆ = d • e
  eu : ⁅e,u⁆ = r • nextH
  ev : ⁅e,v⁆ = s • nextH

namespace Gap

variable (G H I : Gap F L u v)

def det : F := G.a*G.d-G.b*G.c

def lineDet : F := G.r*H.s-G.s*H.r

def turn : F := G.s*(H.b*H.r-H.a*H.s)-G.r*(H.d*H.r-H.c*H.s)

/-- Applying [v,u] to this vector gives zero. -/
def witness : L :=
  (G.d*G.r-G.c*G.s) • ⁅G.h,u⁆ - (G.b*G.r-G.a*G.s) • ⁅G.h,v⁆

theorem hD : ⁅G.h,⁅v,u⁆⁆ = (G.c-G.b) • G.e := by
  rw [right_commutator, G.hvu, G.huv, sub_smul]

theorem aD : ⁅⁅G.h,u⁆,⁅v,u⁆⁆ = (G.b*G.r-G.a*G.s) • G.nextH := by
  rw [right_commutator, G.huv, G.huu, smul_lie, smul_lie, G.eu, G.ev, smul_smul,
    smul_smul, sub_smul]

theorem bD : ⁅⁅G.h,v⁆,⁅v,u⁆⁆ = (G.d*G.r-G.c*G.s) • G.nextH := by
  rw [right_commutator, G.hvv, G.hvu, smul_lie, smul_lie, G.eu, G.ev, smul_smul,
    smul_smul, sub_smul]

theorem eD : ⁅G.e,⁅v,u⁆⁆ = G.s • ⁅G.nextH,u⁆ - G.r • ⁅G.nextH,v⁆ := by
  rw [right_commutator, G.ev, G.eu, smul_lie, smul_lie]

theorem witness_d : ⁅G.witness,⁅v,u⁆⁆ = 0 := by
  rw [witness, sub_lie, smul_lie, smul_lie, G.aD, G.bD, smul_smul, smul_smul,
    mul_comm, sub_self]

theorem witness_u : ⁅G.witness,u⁆ = (G.det*G.r) • G.e := by
  rw [witness, sub_lie, smul_lie, smul_lie, G.huu, G.hvu, smul_smul, smul_smul,
    ← sub_smul, det]
  congr 1
  ring

theorem witness_v : ⁅G.witness,v⁆ = (G.det*G.s) • G.e := by
  rw [witness, sub_lie, smul_lie, smul_lie, G.huv, G.hvv, smul_smul, smul_smul,
    ← sub_smul, det]
  congr 1
  ring

theorem witness_det (hG : G.det ≠ 0) (hH : H.det ≠ 0) (hl : G.lineDet H ≠ 0) :
    (G.det*G.r)*(H.det*H.s) - (G.det*G.s)*(H.det*H.r) ≠ 0 := by
  convert mul_ne_zero (mul_ne_zero hG hH) hl using 1
  unfold lineDet
  ring

theorem double_step (h : G.nextH = H.h) :
    chain ⁅v,u⁆ G.e 2 = G.turn H • H.nextH := by
  change ⁅⁅G.e,⁅v,u⁆⁆,⁅v,u⁆⁆ = _
  rw [G.eD, h, sub_lie, smul_lie, smul_lie, H.aD, H.bD, smul_smul, smul_smul,
    ← sub_smul, turn]

theorem triple_step (h : G.nextH = H.h) (h' : H.nextH = I.h) :
    chain ⁅v,u⁆ G.e 3 = (G.turn H * (I.c-I.b)) • I.e := by
  change ⁅chain ⁅v,u⁆ G.e 2,⁅v,u⁆⁆ = _
  rw [G.double_step H h, h', smul_lie, I.hD, smul_smul]

/-- Independence of the two test rows and propagation of e through
successive triples give a lower bound on every indicated homogeneous
piece containing the odd commutators. -/
theorem odd_width_of_gaps (T : ℕ → Gap F L u v) {N n m : ℕ}
    (W : Submodule F L) [Module.Finite F W]
    (he : ∀ i ≤ N, (T i).e ≠ 0)
    (hnext : ∀ i < N, (T i).nextH = (T (i+1)).h)
    (hskew : ∀ i ≤ N, (T i).c ≠ (T i).b)
    (hturn : ∀ i, i+2 ≤ N → (T i).turn (T (i+1)) ≠ 0)
    (h₀ : (T 0).det ≠ 0) (h₁ : (T 1).det ≠ 0)
    (hline : (T 0).lineDet (T 1) ≠ 0)
    (hi : 1+2*m ≤ N) (hn : n ≤ 3*m)
    (hu : chain ⁅v,u⁆ u n ∈ W) (hv : chain ⁅v,u⁆ v n ∈ W) :
    2 ≤ Module.finrank F W := by
  refine run_odd_width W he ?_ hi hn (T 0).witness_d (T 1).witness_d
    (T 0).witness_u (T 0).witness_v (T 1).witness_u (T 1).witness_v
    ((T 0).witness_det (T 1) h₀ h₁ hline) hu hv
  intro i hi'
  exact ⟨_, mul_ne_zero (hturn i hi') (sub_ne_zero.mpr (hskew (i+2) hi')),
    (T i).triple_step (T (i+1)) (T (i+2)) (hnext i (by omega)) (hnext (i+1) (by omega))⟩


/-- Fixed-basis form with two distinct factors. The parameters are the
previous and current slopes. -/
structure DistinctForm (l k : F) : Prop where
  first : G.a = 1
  upper : 2*G.b = -k
  lower : 2*G.c = -l
  last : G.d = k*l
  stepU : G.r = 1
  stepV : G.s = -k

/-- The normalized repeated-factor case. A root gap has (r,s)=(1,0)
and a nonroot gap has s=1. -/
structure RepeatedForm : Prop where
  lower : G.c = 1
  last : G.d = 0
  nonzero : G.b ≠ 0
  nonsymmetric : G.b ≠ 1

theorem distinct_det {l k : F} (h : G.DistinctForm l k)
    (h₃ : (3:F) ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0) : G.det ≠ 0 := by
  have he : 4*G.det = 3*k*l := by
    unfold det
    rw [h.first, h.last]
    linear_combination -(2*G.c)*h.upper + k*h.lower
  intro hzero
  rw [hzero, mul_zero] at he
  exact mul_ne_zero (mul_ne_zero h₃ hk) hl he.symm

theorem distinct_skew {l k : F} (h : G.DistinctForm l k) (hne : l ≠ k) : G.c ≠ G.b := by
  intro he
  apply hne
  linear_combination h.lower - h.upper - 2*he

theorem distinct_step {l k m : F} (hG : G.DistinctForm l k)
    (hH : H.DistinctForm k m) (h₂ : (2:F) ≠ 0) :
    G.turn H = -k*m ∧ G.lineDet H = k-m := by
  constructor
  · apply mul_left_cancel₀ h₂
    unfold turn
    rw [hG.stepU, hG.stepV, hH.first, hH.last, hH.stepU, hH.stepV]
    linear_combination -k*hH.upper - m*hH.lower
  · unfold lineDet
    rw [hG.stepU, hG.stepV, hH.stepU, hH.stepV]
    ring

theorem repeated_det (h : G.RepeatedForm) : G.det ≠ 0 ∧ G.c ≠ G.b := by
  unfold det
  rw [h.last, h.lower, mul_zero, mul_one, zero_sub]
  exact ⟨neg_ne_zero.mpr h.nonzero, Ne.symm h.nonsymmetric⟩

theorem alternating_step (hH : H.RepeatedForm)
    (h : (G.r = 1 ∧ G.s = 0 ∧ H.s = 1) ∨ (G.s = 1 ∧ H.r = 1 ∧ H.s = 0)) :
    G.turn H ≠ 0 ∧ G.lineDet H ≠ 0 := by
  rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
    simp [turn, lineDet, hH.lower, hH.last, hH.nonzero, h₁, h₂, h₃]

/-- The early odd-degree lower bound in the distinct-factor case. -/
theorem odd_width_distinct (T : ℕ → Gap F L u v) (k : ℕ → F) {N n m : ℕ}
    (W : Submodule F L) [Module.Finite F W]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (he : ∀ i ≤ N, (T i).e ≠ 0)
    (hnext : ∀ i < N, (T i).nextH = (T (i+1)).h)
    (hform : ∀ i ≤ N, (T i).DistinctForm (k i) (k (i+1)))
    (hnz : ∀ i ≤ N+1, k i ≠ 0)
    (hne : ∀ i ≤ N, k i ≠ k (i+1))
    (hi : 1+2*m ≤ N) (hn : n ≤ 3*m)
    (hu : chain ⁅v,u⁆ u n ∈ W) (hv : chain ⁅v,u⁆ v n ∈ W) :
    2 ≤ Module.finrank F W := by
  have hdet (i : ℕ) (h : i ≤ N) : (T i).det ≠ 0 :=
    (T i).distinct_det (hform i h) h₃ (hnz i (by omega)) (hnz (i+1) (by omega))
  have step (i : ℕ) (h : i < N) := (T i).distinct_step (T (i+1))
    (hform i h.le) (hform (i+1) h) h₂
  refine odd_width_of_gaps T W he hnext ?_ ?_ (hdet 0 (by omega))
    (hdet 1 (by omega)) ?_ hi hn hu hv
  · exact fun i h => (T i).distinct_skew (hform i h) (hne i h)
  · intro i h
    rw [(step i (by omega)).1]
    exact mul_ne_zero (neg_ne_zero.mpr (hnz (i+1) (by omega))) (hnz (i+2) (by omega))
  · rw [(step 0 (by omega)).2]
    exact sub_ne_zero.mpr (hne 1 (by omega))

/-- The early odd-degree lower bound for alternating root and nonroot gaps. -/
theorem odd_width_alternating (T : ℕ → Gap F L u v) {N n m : ℕ}
    (W : Submodule F L) [Module.Finite F W]
    (he : ∀ i ≤ N, (T i).e ≠ 0)
    (hnext : ∀ i < N, (T i).nextH = (T (i+1)).h)
    (hform : ∀ i ≤ N, (T i).RepeatedForm)
    (halt : ∀ i < N, ((T i).r = 1 ∧ (T i).s = 0 ∧ (T (i+1)).s = 1) ∨
      ((T i).s = 1 ∧ (T (i+1)).r = 1 ∧ (T (i+1)).s = 0))
    (hi : 1+2*m ≤ N) (hn : n ≤ 3*m)
    (hu : chain ⁅v,u⁆ u n ∈ W) (hv : chain ⁅v,u⁆ v n ∈ W) :
    2 ≤ Module.finrank F W := by
  have hdet (i : ℕ) (h : i ≤ N) := (T i).repeated_det (hform i h)
  have step (i : ℕ) (h : i < N) := (T i).alternating_step (T (i+1))
    (hform (i+1) h) (halt i h)
  exact odd_width_of_gaps T W he hnext (fun i h => (hdet i h).2)
    (fun i h => (step i (by omega)).1) (hdet 0 (by omega)).1
    (hdet 1 (by omega)).1 (step 0 (by omega)).2 hi hn hu hv

end Gap
end Kourovka1489.Actions

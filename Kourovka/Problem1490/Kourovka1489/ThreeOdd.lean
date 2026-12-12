import Kourovka1489.ThreeTable

/-! # Successive nonzero turns force wide odd degrees -/

namespace Kourovka1489.Three

open Actions Weights

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {u v : L} {G H I J : Gap F L u v} {W : ℕ → Submodule F L}

theorem lines_differ [Module.Finite F (W 4)] [Module.Finite F (W 5)] (h : Homogeneous W)
    (hu : u ∈ W 1) (hv : v ∈ W 1) (h₄ : Module.finrank F (W 4) ≤ 2)
    (h₅ : Module.finrank F (W 5) ≤ 2)
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (hf : (5:F) ≠ 0)
    (hG : Good G) (hH : Good H) (hI : Good I) (hJ : Good J)
    (hl : G.nextH = H.h) (hl' : H.nextH = I.h) (hl'' : I.nextH = J.h) :
    G.lineDet H ≠ 0 := by
  intro he
  have ex : ∃ a b : F, a*G.r-b*(-G.s) ≠ 0 := by
    rcases hG.line with ha | hb
    · exact ⟨1,0,by simpa using ha⟩
    · exact ⟨0,1,by simpa using hb⟩
  obtain ⟨a,b,hd⟩ := ex
  have hx := (W 1).add_mem ((W 1).smul_mem a hu) ((W 1).smul_mem b hv)
  have hy := (W 1).add_mem ((W 1).smul_mem (-G.s) hu) ((W 1).smul_mem G.r hv)
  apply no_pair h hx hy h₄ h₅ h₂ h₃ hf (hG.change hd) (hH.change hd)
    (hI.change hd) (hJ.change hd) hl hl' hl''
  · change -G.s*G.r+G.r*G.s = 0
    ring
  · change -G.s*H.r+G.r*H.s = 0
    unfold Gap.lineDet at he
    linear_combination he

theorem odd_mem (h : Homogeneous W) (hu : u ∈ W 1) (hv : v ∈ W 1)
    {z : L} (hz : z ∈ W 1) (n : ℕ) :
    chain ⁅v,u⁆ z n ∈ W (2*n+1) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+(1+1) by omega, chain]
    exact h ih (h hv hu)

theorem odd_rank [∀ j, Module.Finite F (W j)] {p m : ℕ} [CharP F p]
    (hp : 5 < p) (h : Homogeneous W) (hu : u ∈ W 1) (hv : v ∈ W 1)
    (h₄ : Module.finrank F (W 4) ≤ 2) (h₅ : Module.finrank F (W 5) ≤ 2)
    (T : ℕ → Gap F L u v) (hG : ∀ i ≤ 2*m+3, Good (T i))
    (hl : ∀ i < 2*m+3, (T i).nextH = (T (i+1)).h)
    (n : ℕ) (hn : n ≤ m) : 2 ≤ Module.finrank F (W (2*n+1)) := by
  have h₂ : (2:F) ≠ 0 := by
    simpa using nat_ne_zero_of_lt (F := F) (by decide : 0 < 2) (by omega : 2 < p)
  have h₃ : (3:F) ≠ 0 := by
    simpa using nat_ne_zero_of_lt (F := F) (by decide : 0 < 3) (by omega : 3 < p)
  have hf : (5:F) ≠ 0 := by
    simpa using nat_ne_zero_of_lt (F := F) (by decide : 0 < 5) hp
  have hline (i : ℕ) (hi : i ≤ 2*m) : (T i).lineDet (T (i+1)) ≠ 0 :=
    lines_differ h hu hv h₄ h₅ h₂ h₃ hf (hG i (by omega)) (hG (i+1) (by omega))
      (hG (i+2) (by omega)) (hG (i+3) (by omega))
      (hl i (by omega)) (hl (i+1) (by omega)) (hl (i+2) (by omega))
  refine Gap.odd_width_of_gaps (N := 2*m+1) (m := m) T (W (2*n+1))
    (fun i hi => (hG i (by omega)).e) (fun i hi => hl i (by omega))
    (fun i hi => (hG i (by omega)).skew) ?_
    (hG 0 (by omega)).det (hG 1 (by omega)).det (hline 0 (by omega))
    (by omega) (by omega) (odd_mem h hu hv hu n) (odd_mem h hu hv hv n)
  intro i hi
  exact turn_of_lineDet h hu hv h₄ h₂ (hG i (by omega)) (hG (i+1) (by omega))
    (hG (i+2) (by omega)) (hl i (by omega)) (hl (i+1) (by omega)) (hline i (by omega))

end Kourovka1489.Three

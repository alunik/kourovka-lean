import Kourovka1489.WeightsGenerators

/-!
# The repeated-gap obstruction with basis-free fusion inputs

All indices in the hypotheses on group widths and doubles are zero-based.
Thus the piece in Lie degree j+1 corresponds to the group factor of index j.
-/

namespace Kourovka1489.Weights

open Finset

universe u

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] {W : ℕ → Submodule F L}
variable (G : Type u) [Group G] [Finite G] {p a b D i : ℕ} {f : ℕ → ℕ}

theorem gap_odd (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hD : 2 ≤ D) (h₀ : i ∈ doublesAt G p f b) (h₁ : i+D ∈ doublesAt G p f b)
    (hs : ∀ q ≤ D-2, width G p (i+1+q) = 1) : D % 2 = 1 := by
  have ho := consecutive_doubles_odd G hp hG hf h₀ h₁ (by omega) (by
    intro j hj hj' hd
    have hh := hs (j-(i+1)) (by omega)
    rw [Nat.add_sub_of_le hj] at hh
    have hw := (mem_filter.mp hd).2.2.2
    omega)
  rwa [Nat.add_sub_cancel_left] at ho

/-- Five free doubles at common spacing D separated by singleton strings
are incompatible with two generators and rank one in degrees 2 through D-1.
The Lie hypotheses are stated without choosing generators or coefficients. -/
theorem no_repeated_fusion [CharP F p] [∀ n, Module.Finite F (W n)]
    (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hend : f (Group.nilpotencyClass G) = a)
    (h : Homogeneous W) (hdim : ∀ j, Module.finrank F (W (j+1)) ≤ width G p j)
    (hD : 5 ≤ D) (hle : 2*D ≤ p) (ha : (a+4)^2 < p)
    (hw₀ : width G p 0 = 2) (hi : ∀ j, 1 ≤ j → j < D-1 → width G p j = 1)
    (hwidth : ∀ j, 1 ≤ j → j < p → width G p j ≤ 2)
    (hb : ∀ k ≤ 4, i+k*D ∈ doublesAt G p f b)
    (hs : ∀ k ≤ 3, ∀ q ≤ D-2, width G p (i+k*D+1+q) = 1)
    (hlarge : ∀ k ≤ 4, 2 ≤ Module.finrank F (W (i+k*D+1)))
    (hcov : ∀ k ≤ 4, ∀ z ∈ W (i+k*D), z ≠ 0 →
      ∀ w ∈ W (i+k*D+1), ∃ x ∈ W 1, ⁅z,x⁆ = w)
    (hdet : ∀ k ≤ 3, ∀ z ∈ W (i+k*D+1), z ≠ 0 → ∃ x ∈ W 1, ⁅z,x⁆ ≠ 0)
    (hact : ∀ k ≤ 3, ∀ q < D-2, ∃ z ∈ W (i+k*D+1+q+1), ∃ x ∈ W 1, ⁅z,x⁆ ≠ 0) :
    False := by
  have hodd : D % 2 = 1 := gap_odd G hp hG hf (i := i) (b := b) (by omega)
    (by simpa using hb 0 (by decide)) (by simpa using hb 1 (by decide))
    (by simpa using hs 0 (by decide))
  have hsmall (j : ℕ) (hj : 2 ≤ j) (hlt : j < D) : Module.finrank F (W j) ≤ 1 := by
    have hh := (hdim (j-1)).trans (hi (j-1) (by omega) (by omega)).le
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
  obtain ⟨X,Y,P,hrel⟩ := exists_generators_rel h ((hdim 0).trans hw₀.le)
    (hsmall 3 (by decide) (by omega))
  have incoming (k : ℕ) (hk : k ≤ 4) : Incoming W X Y (i+k*D+1) := by
    apply P.incoming (hlarge k hk)
    rw [Nat.add_sub_cancel]
    exact hcov k hk
  have broad (k : ℕ) (hk : k ≤ 3) : Broad W X Y (i+k*D+1) :=
    P.broad (incoming k (by omega)) (hdet k hk)
  have hstrings (k : ℕ) (hk : k ≤ 3) : Singletons W X Y (D-2) (i+k*D+1) := by
    have ht : Thin W X Y (D-2) (i+k*D+1) := by
      apply P.thin h (by omega)
      · intro q hq
        rw [show i+k*D+1+1+q = i+k*D+1+q+1 by omega]
        exact (hdim _).trans (hs k hk q hq).le
      · intro q hq
        rw [show i+k*D+1+1+q = i+k*D+1+q+1 by omega]
        exact hact k hk q hq
    have hd := incoming (k+1) (by omega)
    rw [Nat.succ_mul, show i+(k*D+D)+1 = i+k*D+1+(D-2+2) by omega] at hd
    exact ht.common_kernel h P.x P.y (broad k hk) hd hrel (by omega) (by omega : D-2+2 ≤ p)
      (fun j hj hlt => hsmall j hj (by omega))
  apply no_repeated_strings G hp hG hf hend (i := i+1) h P.x P.y hrel _ _ hdim hodd
    hD hle ha hw₀ hi hwidth
  · intro k hk
    rw [show i+1+k*D = i+k*D+1 by omega]
    exact hstrings k hk
  · intro k hk
    rw [show i+1+k*D = i+k*D+1 by omega]
    exact broad k hk

end Kourovka1489.Weights

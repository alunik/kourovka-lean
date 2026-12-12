import Tolstykh.Interpolation
import Bergman.Simultaneous
import Bergman.Rename
import Bergman.Symmetric
import Bergman.Words

/-!
# Kourovka 16.89 (G. M. Bergman, communicated by V. Tolstykh)

For each generating set of the automorphism group of an infinite-rank free group,
there is a finite bound on the lengths of the group words required.
-/

set_option autoImplicit false
namespace Bergman

open Tolstykh
open FreeGroup (freeGroupCongr)
universe u

theorem bounded {X : Type u} [Infinite X] (L : AutF X → ℕ)
    (hi : ∀ p, L p⁻¹ = L p) (hm : ∀ p q, L (p * q) ≤ L p + L q) :
    ∃ b : ℕ, ∀ p, L p ≤ b := by
  have inv (p : Equiv.Perm X) : freeGroupCongr p⁻¹ = (freeGroupCongr p)⁻¹ :=
    (FreeGroup.freeGroupCongr_symm p).symm
  have mul (p q : Equiv.Perm X) :
      freeGroupCongr (p * q) = (freeGroupCongr p) * (freeGroupCongr q) :=
    (FreeGroup.freeGroupCongr_trans q p).symm
  obtain ⟨C, hc⟩ := sym_bound (fun p : Equiv.Perm X => L (freeGroupCongr p))
    (fun p => by rw [inv, hi]) (fun p q => by rw [mul]; exact hm _ _)
  have main : ∃ B : ℕ, ∀ f : AutF X, LargeFix f → L f ≤ B := by
    by_contra hn
    have bad (n : ℕ) : ∃ f : AutF X, LargeFix f ∧ n < L f := by
      by_contra hh
      exact hn ⟨n, fun f hf => le_of_not_gt fun h => hh ⟨f, hf, h⟩⟩
    choose f fix long using bad
    obtain ⟨e, r, wf, pick⟩ := arrange X
    choose p hp using fun n => pick (f n) (fix n)
    let a (n : ℕ) := freeGroupCongr (p n)
    let h (n : ℕ) := a n * f n * (a n)⁻¹
    obtain ⟨d, hd⟩ := simultaneous e h wf hp
    have upper (n : ℕ) : L (f n) ≤ 2 * L d + 4 * C := by
      let s := freeGroupCongr (perm e n)
      have step : L (h n) ≤ 2 * L d + 2 * C := by
        rw [hd n]
        have hs : L s ≤ C := hc (perm e n)
        have t1 := hm d s
        have t2 := hm (d * s) d⁻¹
        have t3 := hm (d * s * d⁻¹) s⁻¹
        rw [hi] at t2 t3
        change L (d * s * d⁻¹ * s⁻¹) ≤ _
        omega
      have rev : (a n)⁻¹ * h n * a n = f n := by
        dsimp only [h]
        rw [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]
      have ha : L (a n) ≤ C := hc (p n)
      have t1 := hm (a n)⁻¹ (h n)
      have t2 := hm ((a n)⁻¹ * h n) (a n)
      rw [rev] at t2
      rw [hi] at t1
      omega
    exact (Nat.not_lt_of_le (upper (2 * L d + 4 * C))) (long _)
  obtain ⟨B, hb⟩ := main
  refine ⟨B+B, fun f => ?_⟩
  obtain ⟨g, hg, hf⟩ := interpolate f
  have le := (hm g (g⁻¹ * f)).trans (Nat.add_le_add (hb g hg) (hb _ hf))
  rwa [mul_inv_cancel_left] at le

/-- The width convention in 16.88 and the group of 16.89. -/
theorem kourovka_16_89 {X : Type u} [Infinite X]
    (S : Set (MulAut (FreeGroup X))) (hS : Subgroup.closure S = ⊤) :
    ∃ N : ℕ, ∀ f : MulAut (FreeGroup X), ∃ w : List (MulAut (FreeGroup X)),
      w.length ≤ N ∧ (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.prod = f :=
  width_of_bounded bounded S hS

end Bergman

#check Bergman.kourovka_16_89
#print axioms Bergman.kourovka_16_89

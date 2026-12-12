import K2148.JumpPath
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Building a periodic word with three asymmetric long jumps. -/
namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ} {a b : G}

namespace Jumps

theorem far_power (hp : X.Proper) (hinf : Function.Injective (fun i : ℕ => a ^ i))
    (r l : G) (N : ℕ) : ∃ i : ℕ, N < X.d 1 (r*a^i*l) := by
  have hi : Function.Injective (fun i : ℕ => r*a^i*l) := by
    intro i j hij
    exact hinf (mul_left_cancel (mul_right_cancel hij))
  by_contra! h
  apply Set.infinite_range_of_injective hi
  apply (hp 1 N).subset
  rintro _ ⟨i, rfl⟩
  exact h i

theorem three_jumps (hp : X.Proper) (hinf : Function.Injective (fun i : ℕ => a ^ i))
    (r l : G) (N K : ℕ) :
    ∃ m : ℕ → ℕ,
      (∀ i < 3, N+100*K < X.d 1 (r*a^(m i)*l)) ∧
      (∀ i < 3, ∀ j < 3, i ≠ j →
        X.d 1 (r*a^(m i)*l) + 100*K < X.d 1 (r*a^(m j)*l) ∨
        X.d 1 (r*a^(m j)*l) + 100*K < X.d 1 (r*a^(m i)*l)) := by
  obtain ⟨i,hi⟩ := far_power hp hinf r l (N+100*K)
  obtain ⟨j,hj⟩ := far_power hp hinf r l (X.d 1 (r*a^i*l) + 100*K)
  obtain ⟨k,hk⟩ := far_power hp hinf r l (X.d 1 (r*a^j*l) + 100*K)
  let m : ℕ → ℕ := fun x => if x = 0 then i else if x = 1 then j else k
  refine ⟨m, ?_, ?_⟩
  · intro x hx
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
      simp [m] <;> omega
  · intro x hx y hy hxy
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl | rfl | rfl <;>
        simp [m] <;> omega

end Jumps

open Jumps

/-- The conjugated word has geodesics of every positive power exhibiting
the same three lengths in the same cyclic order. -/
theorem jump_word (hp : X.Proper) (hs : X.Shortcuts Y H) (hf : X.Forced Y H K)
    {a b : G} (ha : a ∈ H) (hinf : Function.Injective (fun i : ℕ => a ^ i)) (hb : b ∉ H) :
    ∃ r : G, ∃ i j k : ℤ, Nonempty
      (X.JumpPattern Y H K (r*(a^i*b*a^j*b*a^k*b)*r⁻¹)) := by
  obtain ⟨l,hl,r,hr,c,hb',hc⟩ := shortest_rep Y hb
  obtain ⟨q,hq,h0,hc'⟩ := Y.geodesic 1 c
  let N := (Finset.range (Y.d 1 c)).sup (fun j => X.d (q j) (q (j+1)))
  have hN : ∀ j < Y.d 1 c, X.d (q j) (q (j+1)) ≤ N := by
    intro j hj
    exact Finset.le_sup (f := fun j => X.d (q j) (q (j+1))) (Finset.mem_range.mpr hj)
  obtain ⟨m,hlong,hgap⟩ := three_jumps hp hinf r l N K
  let u : ℕ → G := fun i => r*a^(m i)*l
  have hu : ∀ i < 3, u i ∈ H := fun i _ => H.mul_mem (H.mul_mem hr (H.pow_mem ha _)) hl
  have hpat := patterned hs hf hc hu hlong hgap hq.1 h0 hc' hN
  refine ⟨r, m 0, m 1, m 2, ?_⟩
  rw [zpow_natCast, zpow_natCast, zpow_natCast, hb']
  have he : r*(a^(m 0)*(l*c*r)*a^(m 1)*(l*c*r)*a^(m 2)*(l*c*r))*r⁻¹ = period u c := by
    unfold period u
    group
  rw [he]
  exact hpat

end K2148.Cay

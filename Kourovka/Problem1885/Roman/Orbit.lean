import Roman.OrbitHalf
import Roman.OrbitLine
import Roman.OrbitDiff
import Roman.OrbitQuad

/-! In groups with rational intersections, conjugacy orbits consisting of
pairwise commuting elements are periodic. -/

namespace Roman

open Orbit

theorem orbitLaw {G : Type*} [Group G] (h : IC G) : OrbitLaw G := by
  intro a t hc
  by_contra! hn
  have hF : Free a t := ⟨hc, hn⟩
  have fg := hF.fg h
  obtain ⟨p, l, x, d, hl, hd, hline⟩ := hF.line h (hF.rat_orbit h fg)
  let y (n : ℕ) := sh a t (p + l * n)
  have hy : Function.Injective y := by
    intro i j he
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hl (add_left_cancel (hF.inj he)))
  have hyB (n : ℕ) : y n ∈ A a t := sh_mem _ _ _
  have hfy (n : ℕ) : MulAut.conj (t^l) (y n) = y (n+1) := by
    unfold y
    rw [sh_add]
    congr 1
    push_cast
    ring
  have hfB : ∀ z ∈ A a t, (MulAut.conj (t^l)).symm z ∈ A a t := by
    intro z hz
    simpa only [MulAut.conj_symm_apply, MulAut.conj_apply, zpow_neg, inv_inv] using
      conj_mem hz (-l)
  obtain ⟨c, hcB, hi, hb, hc'⟩ := diff_fixed (A a t) (MulAut.conj (t^l))
    hF.ab fg hfB y hy hyB hfy x d hd hline
  have hsep (i : ℤ) (hi : (t^l)^i ∈ A a t) : i = 0 := by
    rw [← zpow_mul] at hi
    exact (mul_eq_zero.mp (hF.separate hi)).resolve_left hl
  exact quadratic h (A a t) hF.ab fg (hyB 0) hcB hsep hb hc' hi

end Roman

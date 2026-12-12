import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Basic

/-!
The ring obstruction for Kourovka 10.8. The variable y denotes the inverse translation.
Reassociate products only after pulling them back to the group.
-/

open Filter Topology

universe u

namespace K108

private theorem difference_step {G : Type} [Group G]
    {A : Type u} [NonUnitalNonAssocRing A]
    (f : G → A) (hm : ∀ g h, f (g * h) = f g * f h) (z x y r : G)
    (hz : ∀ g : G, Commute z g)
    (hx : x * r * x⁻¹ = z * (y * r * y))
    (hy : y * (r * r) * y = r * r) (j : ℕ) :
    f x * (f (z ^ j) * (f 1 - f r)) * f (x⁻¹) +
      f y * (f (z ^ (j + 1)) * (f r - f r * f r)) * f y +
      f (z ^ (j + 1)) * (f r * f r - f 1) =
    f (z ^ j) - f (z ^ (j + 1)) := by
  have slide (i : ℕ) (w v t : G) :
      f w * (f (z ^ i) * f v) * f t = f (z ^ i * (w * v * t)) := by
    simp only [← hm]
    rw [← mul_assoc w, ((hz w).pow_left i).symm.eq]
    simp only [mul_assoc]
  have left : f x * (f (z ^ j) * (f 1 - f r)) * f (x⁻¹) =
      f (z ^ j) - f (z ^ (j + 1) * (y * r * y)) := by
    rw [mul_sub, mul_sub, sub_mul, slide, slide, mul_one, mul_inv_cancel, mul_one,
      hx, ← mul_assoc (z ^ j) z, ← pow_succ]
  have middle : f y * (f (z ^ (j + 1)) * (f r - f r * f r)) * f y =
      f (z ^ (j + 1) * (y * r * y)) - f (z ^ (j + 1) * (r * r)) := by
    rw [← hm r r, mul_sub, mul_sub, sub_mul, slide, slide, hy]
  have right : f (z ^ (j + 1)) * (f r * f r - f 1) =
      f (z ^ (j + 1) * (r * r)) - f (z ^ (j + 1)) := by
    rw [← hm r r, mul_sub, ← hm, ← hm, mul_one]
  rw [left, middle, right, sub_add_sub_cancel, sub_add_sub_cancel]

private theorem difference_sum {G : Type} [Group G]
    {A : Type u} [NonUnitalNonAssocRing A]
    (f : G → A) (hm : ∀ g h, f (g * h) = f g * f h) (z x y r : G)
    (hz : ∀ g : G, Commute z g)
    (hx : x * r * x⁻¹ = z * (y * r * y))
    (hy : y * (r * r) * y = r * r) (n : ℕ) :
    f x * ((∑ j ∈ Finset.range n, f (z ^ j)) * (f 1 - f r)) * f (x⁻¹) +
      f y * ((∑ j ∈ Finset.range n, f (z ^ (j + 1))) * (f r - f r * f r)) * f y +
      (∑ j ∈ Finset.range n, f (z ^ (j + 1))) * (f r * f r - f 1) =
    f 1 - f (z ^ n) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    difference_step f hm z x y r hz hx hy]
  simpa only [pow_zero] using Finset.sum_range_sub' (fun j => f (z ^ j)) n

/-- The witness identities force f(c) into every neighbourhood of f(1). -/
theorem obstruction {G : Type} [Group G] [TopologicalSpace G] (c : G)
    (hw : ∀ V ∈ 𝓝 (1 : G), ∃ (n : ℕ) (z : G) (x y r : ℕ → G),
      z ^ n = c ∧ (∀ g : G, Commute z g) ∧
      (∀ k, x k ∈ V ∧ (x k)⁻¹ ∈ V ∧ y k ∈ V) ∧ Tendsto r atTop (𝓝 1) ∧
      (∀ k, x k * r k * (x k)⁻¹ = z * (y k * r k * y k)) ∧
      (∀ k, y k * (r k * r k) * y k = r k * r k))
    {A : Type u} [NonUnitalNonAssocRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : G → A) (hf : Continuous f) (hm : ∀ g h, f (g * h) = f g * f h) :
    ∀ O ∈ 𝓝 (f 1), f c ∈ O := by
  intro O hO
  -- First separate the group variables from the three small ring differences.
  let H : (G × G × G) × (A × A × A) → A := fun p =>
    f 1 - (f p.1.1 * p.2.1 * f p.1.2.1 + f p.1.2.2 * p.2.2.1 * f p.1.2.2 + p.2.2.2)
  have hH : Continuous H := by
    unfold H
    fun_prop
  have hpre : H ⁻¹' O ∈ 𝓝 ((1, 1, 1), (0, 0, 0)) :=
    hH.continuousAt.preimage_mem_nhds (by simpa [H] using hO)
  obtain ⟨L, hL, M, hM, hLM⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hL
  obtain ⟨U', hU', Y, hY, hU'Y⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨n, z, x, y, r, hn, hz, hV, hr, hx, hy⟩ :=
    hw (U ∩ (U' ∩ Y)) (inter_mem hU (inter_mem hU' hY))
  -- Once n and z have been chosen, both sums are independent of k.
  let D := ∑ j ∈ Finset.range n, f (z ^ j)
  let B := ∑ j ∈ Finset.range n, f (z ^ (j + 1))
  let err : ℕ → A × A × A := fun k =>
    (D * (f 1 - f (r k)), B * (f (r k) - f (r k) * f (r k)), B * (f (r k) * f (r k) - f 1))
  have hp : Tendsto (fun k => f (r k)) atTop (𝓝 (f 1)) := (hf.tendsto 1).comp hr
  have hp2 : Tendsto (fun k => f (r k) * f (r k)) atTop (𝓝 (f 1)) := by
    simpa only [← hm 1 1, one_mul] using hp.mul hp
  have hconst : Tendsto (fun _ : ℕ => f 1) atTop (𝓝 (f 1)) := tendsto_const_nhds
  have herr : Tendsto err atTop (𝓝 (0, 0, 0)) := by
    simpa only [sub_self, mul_zero] using
      ((hconst.sub hp).const_mul D).prodMk_nhds
        (((hp.sub hp2).const_mul B).prodMk_nhds ((hp2.sub hconst).const_mul B))
  obtain ⟨k, hk⟩ := (herr.eventually_mem hM).exists
  have hsmall : (x k, (x k)⁻¹, y k) ∈ L :=
    hUW ⟨(hV k).1.1, hU'Y ⟨(hV k).2.1.2.1, (hV k).2.2.2.2⟩⟩
  have hout : H ((x k, (x k)⁻¹, y k), err k) ∈ O := hLM ⟨hsmall, hk⟩
  simpa only [H, err, D, B, difference_sum f hm z (x k) (y k) (r k) hz (hx k) (hy k),
    hn, sub_sub_cancel] using hout

end K108

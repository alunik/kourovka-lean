import Cartesian.Basic

set_option autoImplicit false
universe u
namespace Cartesian

private theorem split_map_iterate {G K : Type u} [Group G] [Group K]
    (f : G →* K) (a x : G) (k : ℕ) :
    f ((w a)^[k] x) = (w (f a))^[k] (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [w, map_mul, map_inv, ih]

private theorem split_center {G : Type u} [Group G] (a z v : G)
    (hz : z ∈ Subgroup.center G) : w a (z * v) = w a v := by
  rw [← Subgroup.mem_center_iff.mp hz v]
  unfold w
  rw [mul_assoc a (v * z) a⁻¹, mul_assoc v z a⁻¹,
    ← Subgroup.mem_center_iff.mp hz a⁻¹]
  group

/-- Comparison modulo the first piece leaves just the iterated commutator
with the second piece. The depth bound brings both lifts into H. -/
theorem split_piece {S G : Type u} [Group S] [Group G] (s : Seed S)
    (H : Subgroup G) (d : ℕ) (hd : Depth H d)
    (p : H →* S) (hp : Function.Surjective p) (x : H) (hx : p x = s.b)
    (N M : Subgroup G) (hn : N.Normal) (hm : M.Normal)
    (cover : ∃ z ∈ Subgroup.center G, ∃ a ∈ N, ∃ b ∈ M, (x : G) = z * a * b) :
    (¬ N.subgroupOf H ≤ p.ker) ∨ (¬ M.subgroupOf H ≤ p.ker) := by
  obtain ⟨z, hz, n, hn', m, hm', hx'⟩ := cover
  obtain ⟨a, ha⟩ := hp s.t
  let y : H := (w a)^[d+1] x
  have py : p y = s.b := by
    unfold y
    rw [split_map_iterate, ha, hx]
    exact Function.iterate_fixed s.fixed _
  have hmem : (w (a : G))^[d+1] m ∈ H := by
    rw [Function.iterate_succ_apply]
    exact hd a _
  let v : H := ⟨_, hmem⟩
  have vm : v ∈ M.subgroupOf H := by
    have aux (k : ℕ) : (w (a : G))^[k] m ∈ M := by
      induction k with
      | zero => exact hm'
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact M.mul_mem (hm.conj_mem _ ih _) (M.inv_mem ih)
    exact aux (d+1)
  have diff : y / v ∈ N.subgroupOf H := by
    let q := QuotientGroup.mk' N
    have qn : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn'
    have hy : (y : G) = (w (a : G))^[d+1] (x : G) :=
      split_map_iterate H.subtype a x (d+1)
    change (y : G) / (v : G) ∈ N
    apply QuotientGroup.eq_iff_div_mem.mp
    change q (y : G) = q ((w (a : G))^[d+1] m)
    rw [hy, hx', mul_assoc z n m, Function.iterate_succ_apply,
      split_center _ _ _ hz, Function.iterate_succ_apply (w (a : G)) d m]
    rw [split_map_iterate, split_map_iterate]
    simp only [w, map_mul, map_inv, qn, one_mul]
  by_cases h : N.subgroupOf H ≤ p.ker
  · right
    intro h'
    have hdif : p (y / v) = 1 := h diff
    have pv : p v = 1 := h' vm
    rw [map_div, py, pv, div_one] at hdif
    exact s.ne hdif
  · exact Or.inl h

end Cartesian

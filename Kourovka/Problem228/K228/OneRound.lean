import K228.Rule
import K228.LampMeets
import K228.LampCoords
import K228.Statement
import K228.Align
import K228.FinalCone
import K228.OrderedQuot

namespace K228
universe u

private theorem followN {H : Type u} [Group H] {a x y : H} (hx : N a x) (hy : N x y) :
    N a y := by
  induction hy with
  | conj g => exact Final.conjN g hx
  | mul _ _ i j => exact .mul i j

variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
open Word

private theorem coordsExist (d : Cut G) : Nonempty (Coords d) := by
  obtain ⟨X, ga, lo, io, lin, ht, v, vp, hv⟩ := lampCoords d.val d.property
  exact ⟨{ X := X, add := ga, ord := lo, compat := io,
           lin := lin, trivial := ht, v := v, vpos := vp, expand := hv }⟩

/-- The second list moves by the difference of the tails, which fixes the cut. -/
private theorem underDiff {C : Sys G} (d : Cut G) (w z : Word C)
    (hw : ∀ a ∈ w.l, At d a) (hz : ∀ a ∈ z.l, At d a)
    (hg : w.g * z.g⁻¹ ∈ d.val) : Under d (w * star z) := by
  intro a ha
  rcases List.mem_append.mp ha with hl | hr
  · exact ((at_iff d a).mp (hw a hl)).le
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have ht := (at_iff d c).mp (hz c (List.mem_reverse.mp hc))
    rw [move_move, lev_move, lev_rev, ht, shift_diag d (st_mem hg)]

/-- Equal evaluations cancel directly. Each coefficient of the evaluated
difference is a word times its star, so its sign vanishes. -/
private theorem zeroDiff {C : Sys G} {s : Word C → ℤ} (r : Rule s)
    (hc : ∀ u w, s (u*w) = s (w*u)) (hz : ∀ w, s (star w * w) = 0)
    (d : Cut G) (w z : Word C) (hw : ∀ a ∈ w.l, At d a) (hk : ∀ a ∈ z.l, At d a)
    (hg : w.g * z.g⁻¹ ∈ d.val) (he : eval d w = eval d z) :
    s (w * star z) = 0 := by
  rw [r.htest d _ (underDiff d w z hw hk hg) hg, eval_mul_star d w z hg, he]
  have hb : (eval d z * star (eval d z)).b = 0 := by simp
  rw [ite_eq_left hb]
  apply first_all_zero
  intro x
  rw [Eval.mul_f, Eval.star_f, sub_add_cancel, hc, hz]

private theorem buildRound {C : Sys G} {s : Word C → ℤ} (r : Rule s)
    (hc : ∀ u w, s (u*w) = s (w*u)) (hz : ∀ w, s (star w * w) = 0)
    {H : Type u} [Group H] [LinearOrder H] [MulLeftMono H] [MulRightMono H]
    (p : Word C →* H) (hs : ∀ w, p (star w) = (p w)⁻¹)
    (hzero : ∀ w, p w = 1 ↔ s w = 0) (hpos : ∀ w, 1 < p w ↔ 0 < s w) :
    Round G := by
  let f : G →* H := MonoidHom.mk' (fun x => p (tail x)) (fun x y => by
    rw [tail_mul, map_mul])
  have hm : StrictMono f := by
    intro x y h
    rw [← lt_inv_mul_iff_lt, ← map_inv, ← map_mul]
    change 1 < p (tail (x⁻¹ * y))
    rw [hpos, r.tail_eq, mark_pos, lt_inv_mul_iff_lt]
    exact h
  have he : ∀ (d : Cut G) (w z : Word C), (∀ a ∈ w.l, At d a) → (∀ a ∈ z.l, At d a) →
      w.g * z.g⁻¹ ∈ d.val → eval d w = eval d z → p w = p z := by
    intro d w z hw hk hg he
    have e := (hzero _).mpr (zeroDiff r hc hz d w z hw hk hg he)
    rwa [map_mul, hs, mul_inv_eq_one] at e
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, f, hm, ?_⟩
  intro a u v ha hu hv
  obtain ⟨D, x, y, hD, hux, hvy, hx, hy, hxp, hxn, heq⟩ := align ha hu hv
  obtain ⟨z, hz₁, hz₂⟩ := lampMeets p hs he ⟨D,hD⟩ x y hx hy hxp hxn heq
  exact ⟨z, followN (Final.mapN f hux) hz₁, followN (Final.mapN f hvy) hz₂⟩

/-- One enlargement witnessing all old conjugate-semigroup intersections. -/
theorem oneRound
    (haveSign : ∀ C : Sys G, ∃ s : Word C → ℤ, Word.Rule s ∧
      (∀ u w, s (u*w) = s (w*u)) ∧ (∀ w, s (star w) = -s w) ∧
      (∀ w, s (star w * w) = 0) ∧
      (∀ u w, 0 ≤ s u → 0 ≤ s w → 0 ≤ s (u*w) ∧ (s (u*w) = 0 ↔ s u = 0 ∧ s w = 0))) :
    Round G := by
  let C : Sys G := fun d => Classical.choice (coordsExist d)
  obtain ⟨s,r,hc,hi,hz,hm⟩ := haveSign C
  obtain ⟨H,_,_,_,_,p,hs,ho,hp⟩ := orderedQuot s hc hi hz hm
  exact buildRound r hc hz p hs ho hp

end K228

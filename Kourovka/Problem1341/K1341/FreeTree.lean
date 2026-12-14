import K1341.TreeDefs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The integer tree of reduced words

The distance between group elements is the reduced length of their quotient.
The branches from the identity agree on an initial word. Removing that word
leaves two tails whose concatenation, after inverting the first, is reduced.
-/

namespace K1341
namespace WordTree

open FreeGroup List

variable {α : Type} [DecidableEq α]

private lemma inv_reduced {u : List (α × Bool)} (h : IsReduced u) :
    IsReduced (invRev u) := by
  apply IsReduced.of_reduce_eq
  rw [reduce_invRev, h.reduce_eq]

private lemma distinct_heads {s t : α × Bool} (h : s ≠ t) :
    (!s.2) = t.2 ∨ s.1 ≠ t.1 := by
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  by_cases hac : a = c
  · subst c
    left
    cases b <;> cases d <;> simp_all
  · exact Or.inr hac

private lemma reduced_join {s t : α × Bool} {u v : List (α × Bool)}
    (hu : IsReduced (s :: u)) (hv : IsReduced (t :: v)) (h : s ≠ t) :
    IsReduced (invRev (s :: u) ++ (t :: v)) := by
  have h' := inv_reduced hu
  rw [invRev_cons] at h' ⊢
  refine h'.append_overlap ?_ (by simp [invRev])
  change IsReduced ((s.1, !s.2) :: t :: v)
  rw [isReduced_cons_cons]
  refine ⟨fun he => ?_, hv⟩
  exact (distinct_heads h).resolve_right (fun hne => hne he)

/-- Split two reduced words where their initial agreement ends. -/
private lemma fork (u v : List (α × Bool)) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ p a b, u = p ++ a ∧ v = p ++ b ∧ IsReduced (invRev a ++ b) := by
  induction u generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, hv⟩
  | cons s u ih =>
    cases v with
    | nil =>
      exact ⟨[], s :: u, [], rfl, rfl, by rw [List.append_nil]; exact inv_reduced hu⟩
    | cons t v =>
      by_cases h : s = t
      · subst t
        have hu' : IsReduced u := hu.infix ⟨[s], [], by simp⟩
        have hv' : IsReduced v := hv.infix ⟨[s], [], by simp⟩
        obtain ⟨p, a, b, rfl, rfl, hab⟩ := ih v hu' hv'
        exact ⟨s :: p, a, b, rfl, rfl, hab⟩
      · exact ⟨[], s :: u, t :: v, rfl, rfl, reduced_join hu hv h⟩

private def dist (x y : FreeGroup α) : ℤ := FreeGroup.norm (x⁻¹ * y)

private lemma dist_root (x : FreeGroup α) : dist 1 x = x.toWord.length := by
  simp [dist, FreeGroup.norm]

private lemma dist_translate (g x y : FreeGroup α) : dist (g*x) (g*y) = dist x y := by
  simp [dist, mul_assoc]

private lemma dist_comm (x y : FreeGroup α) : dist x y = dist y x := by
  unfold dist
  rw [← FreeGroup.norm_inv_eq (x := x⁻¹ * y)]
  simp only [mul_inv_rev, inv_inv]

private lemma dist_triangle (x y z : FreeGroup α) :
    dist x z ≤ dist x y + dist y z := by
  have h := FreeGroup.norm_mul_le (x⁻¹ * y) (y⁻¹ * z)
  simp only [mul_assoc, mul_inv_cancel_left] at h
  unfold dist
  omega

private lemma dist_fork (x y : FreeGroup α) :
    ∃ p, p <+: x.toWord ∧ p <+: y.toWord ∧
      dist x y + 2 * (p.length : ℤ) = dist 1 x + dist 1 y := by
  obtain ⟨p, a, b, ha, hb, hr⟩ := fork x.toWord y.toWord isReduced_toWord isReduced_toWord
  refine ⟨p, ⟨a, ha.symm⟩, ⟨b, hb.symm⟩, ?_⟩
  have hx : x = mk p * mk a := by rw [mul_mk, ← ha, mk_toWord]
  have hy : y = mk p * mk b := by rw [mul_mk, ← hb, mk_toWord]
  have hd : dist x y = dist (mk a) (mk b) := by rw [hx, hy, dist_translate]
  rw [hd, dist_root, dist_root, ha, hb, dist, inv_mk, mul_mk, FreeGroup.norm, toWord_mk,
    hr.reduce_eq]
  simp only [length_append, invRev_length]
  omega

private lemma dist_prefix {p : List (α × Bool)} {x : FreeGroup α} (hp : p <+: x.toWord) :
    dist 1 (mk p) = (p.length : ℤ) ∧ dist 1 (mk p) + dist (mk p) x = dist 1 x := by
  obtain ⟨a, ha⟩ := hp
  have hr : IsReduced (p ++ a) := by rw [ha]; exact isReduced_toWord
  have hrp := hr.infix (List.prefix_append p a).isInfix
  have hra := hr.infix (List.suffix_append p a).isInfix
  have hd : dist (mk p) x = dist 1 (mk a) := by
    have hx : mk p * mk a = x := by rw [mul_mk, ha, mk_toWord]
    simpa only [mul_one, hx] using dist_translate (mk p) 1 (mk a)
  rw [hd, dist_root, dist_root, dist_root, ← ha]
  simp only [toWord_mk, hrp.reduce_eq, hra.reduce_eq, length_append, Int.natCast_add, and_self]

private lemma prefix_bound {p : List (α × Bool)} {x y : FreeGroup α}
    (hx : p <+: x.toWord) (hy : p <+: y.toWord) :
    dist x y + 2 * (p.length : ℤ) ≤ dist 1 x + dist 1 y := by
  obtain ⟨hp, hpx⟩ := dist_prefix hx
  have hpy := (dist_prefix hy).2
  have h := dist_triangle x (mk p) y
  rw [dist_comm x (mk p)] at h
  omega

private lemma four_point_root (y z w : FreeGroup α) :
    dist 1 y + dist z w ≤ max (dist 1 z + dist y w) (dist 1 w + dist y z) := by
  obtain ⟨p, hpy, hpw, hp⟩ := dist_fork y w
  obtain ⟨q, hqy, hqz, hq⟩ := dist_fork y z
  rcases List.prefix_or_prefix_of_prefix hpy hqy with h | h
  · have hle := prefix_bound (h.trans hqz) hpw
    exact le_max_of_le_left (by omega)
  · have hle := prefix_bound hqz (h.trans hpw)
    exact le_max_of_le_right (by omega)

private lemma median_root (y z : FreeGroup α) :
    ∃ m, dist 1 m + dist m y = dist 1 y ∧
      dist y m + dist m z = dist y z ∧ dist z m + dist m 1 = dist z 1 := by
  obtain ⟨p, hpy, hpz, hp⟩ := dist_fork y z
  obtain ⟨hl, hy⟩ := dist_prefix hpy
  have hz := (dist_prefix hpz).2
  refine ⟨mk p, hy, ?_, ?_⟩
  · rw [dist_comm y (mk p)]
    omega
  · rw [dist_comm z (mk p), dist_comm (mk p) 1, dist_comm z 1]
    omega

private lemma geodesic_root (x : FreeGroup α) (t : ℤ) (ht : 0 ≤ t) (hx : t ≤ dist 1 x) :
    ∃ m, dist 1 m = t ∧ dist 1 m + dist m x = dist 1 x := by
  obtain ⟨h, hh⟩ := dist_prefix (x := x) (List.take_prefix t.toNat x.toWord)
  refine ⟨mk (x.toWord.take t.toNat), ?_, hh⟩
  rw [h, length_take]
  rw [dist_root] at hx
  omega

private lemma dist_start (x y : FreeGroup α) : dist x (x*y) = dist 1 y := by
  simpa only [mul_one] using dist_translate x 1 y

omit [DecidableEq α] in
private lemma shift (x y : FreeGroup α) : ∃ z, y = x * z :=
  ⟨x⁻¹ * y, (mul_inv_cancel_left x y).symm⟩

end WordTree

open WordTree in
/-- Reduced word length gives the free group's left invariant integer tree. -/
theorem freeTreeMetric {α : Type} [DecidableEq α] :
    ∃ d : FreeGroup α → FreeGroup α → ℤ, TreeMetric d ∧ ∀ g x y, d (g*x) (g*y) = d x y := by
  refine ⟨dist, ?_, dist_translate⟩
  refine ⟨?_, ?_, dist_comm, dist_triangle, ?_, ?_, ?_⟩
  · intro x y
    exact Int.natCast_nonneg _
  · intro x y
    simp [dist, inv_mul_eq_one]
  · intro x y t ht hy
    obtain ⟨u, rfl⟩ := shift x y
    rw [dist_start] at hy
    obtain ⟨p, hp⟩ := geodesic_root u t ht hy
    refine ⟨x*p, ?_⟩
    simpa only [dist_start, dist_translate] using hp
  · intro x y z
    obtain ⟨u, rfl⟩ := shift x y
    obtain ⟨v, rfl⟩ := shift x z
    obtain ⟨p, hp⟩ := median_root u v
    refine ⟨x*p, ?_⟩
    rw [dist_comm (x*p) x, dist_comm (x*v) x]
    rw [dist_comm p 1, dist_comm v 1] at hp
    simpa only [dist_start, dist_translate] using hp
  · intro x y z w
    obtain ⟨u, rfl⟩ := shift x y
    obtain ⟨v, rfl⟩ := shift x z
    obtain ⟨r, rfl⟩ := shift x w
    simpa only [dist_start, dist_translate] using four_point_root u v r

end K1341

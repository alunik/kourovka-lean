import K1252.HollandOrbit
import K1252.FiberSpanning
import K1252.PathRank
import K1252.PathCross

/-!
The finite edge bound forces a finite complement to a spanning tree in one
infinite orbit. Cofinite transport then gives faithfulness. Together with
analyticity this yields the required one-sided germs and density of free points.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Path
open Set
variable {ι : Type} {ρ : FreeGroup ι → ℝ → ℝ}

def Action.permutation (ha : Action ρ) : FreeGroup ι →* Perm ℝ where
  toFun w := MulOpposite.op {
    toFun := ρ w
    invFun := ρ w⁻¹
    left_inv := fun v => by
      rw [← ha.mul, mul_inv_cancel, ha.one]
    right_inv := fun v => by
      rw [← ha.mul, inv_mul_cancel, ha.one]
    map_rel_iff' := fun {_ _} => (ha.inc w).le_iff_le }
  map_one' := perm_ext fun v => ha.one v
  map_mul' w u := perm_ext fun v => ha.mul w u v

def Action.letters (ha : Action ρ) : ι → Perm ℝ := fun i => ha.permutation (FreeGroup.of i)

theorem Action.walk_letters (ha : Action ρ) (v : ℝ) (w : FreeGroup ι) :
    walk ha.letters v w = ρ w v := by
  have he : FreeGroup.lift ha.letters = ha.permutation := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    rfl
  rw [walk, he]
  rfl

theorem Generic.faithful {d : ι → ℝ → ℝ} (h : Generic d) {t : ℝ} (ht : t ≠ 0)
    (ha : Action ρ) (he : ∀ i x, ρ (FreeGroup.of i) x = x + t * d i x) :
    ∀ w, w ≠ 1 → ρ w ≠ id := by
  let X := ha.letters
  let p : ℝ := 0
  let Y := Holland.letters X p
  let R := Fiber.Tree.of_transitive (Holland.orbit_surjective X p)
  have hfix : ∀ x, ¬ ∀ i, act x (X i) = x := by
    intro x hx
    exact h.not_common ht x (fun i => (he i x).symm.trans (hx i))
  have hi : Infinite (Holland.Orbit X p) := Holland.orbit_infinite X p hfix
  have hedge (e : Holland.Orbit X p × ι) :
      e.1.val + t * d e.2 e.1.val = (Fiber.dst Y e).val :=
    (he e.2 e.1.val).symm.trans (Holland.orbit_step X p e.1 e.2).symm
  have hf := (h.cotree_bound (dst := Fiber.dst Y) (P := R.OnTree)
    (p := Holland.origin X p) (x := Subtype.val) Subtype.val_injective ht hedge R.connected).1
  intro w hw hid
  apply (Set.infinite_univ (α := Holland.Orbit X p))
  refine (Holland.finite_fixed Y R.rep hf hw).subset ?_
  intro v _
  change walk (Holland.letters X p) v w = v
  apply Subtype.ext
  rw [Holland.orbit_walk]
  exact (ha.walk_letters v.val w).trans (congrFun hid v.val)

theorem Generic.dense_free_points [Countable ι] {d : ι → ℝ → ℝ}
    (h : Generic d) {t : ℝ} (ht : t ≠ 0) (ha : Action ρ)
    (he : ∀ i x, ρ (FreeGroup.of i) x = x + t * d i x)
    (han : ∀ w, AnalyticOnNhd ℝ (ρ w) Set.univ) :
    Dense {x | FreePoint ρ x} :=
  dense_free ha (analytic_germs ha han (h.faithful ht ha he))

end K1252.Path

#print axioms K1252.Path.Generic.dense_free_points

import K2014.Laws
import K2014.Statement

namespace K2014

variable {G H : Type} [Group G] [Group H]

/-- Encode an equality of two words by the vanishing of one word. -/
private theorem transferEq (h : InVar G H) (u v : FreeGroup ℕ)
    (e : ∀ a : ℕ → G, FreeGroup.lift a u = FreeGroup.lift a v) (b : ℕ → H) :
    FreeGroup.lift b u = FreeGroup.lift b v := by
  have he := h (u * v⁻¹) (by
    intro a
    rw [map_mul, map_inv, e a, mul_inv_cancel]) b
  rwa [map_mul, map_inv, mul_inv_eq_one] at he

private def four {A : Type} (x y z w : A) : ℕ → A
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

/-- The defining identities need at most four variables. -/
theorem Laws.of_inVar (l : Laws G) (h : InVar G H) : Laws H := by
  let X := FreeGroup.of (0 : ℕ)
  let Y := FreeGroup.of (1 : ℕ)
  let Z := FreeGroup.of (2 : ℕ)
  let W := FreeGroup.of (3 : ℕ)
  constructor
  · intro x
    have e := transferEq h (X ^ 9) 1 (fun a => by
      rw [map_pow, map_one]
      exact l.ninth _) (four x x x x)
    simpa only [X, map_pow, map_one, FreeGroup.lift_apply_of, four] using e
  · intro x y z w
    let u := cm X Y
    let v := cm Z W
    simpa only [Commute, SemiconjBy, u, v, cm, X, Y, Z, W, map_mul, map_inv,
        FreeGroup.lift_apply_of, four] using
      transferEq h (u * v) (v * u) (fun a => by
        simp only [u, v, cm, map_mul, map_inv]
        exact (l.met (FreeGroup.lift a X) (FreeGroup.lift a Y)
          (FreeGroup.lift a Z) (FreeGroup.lift a W)).eq) (four x y z w)
  · intro x y
    have e := transferEq h (cm (X ^ 3) Y) (cm X Y ^ 3) (fun a => by
      simp only [cm, map_pow, map_mul, map_inv]
      exact l.cube (FreeGroup.lift a X) (FreeGroup.lift a Y)) (four x y y y)
    simpa only [cm, X, Y, map_pow, map_mul, map_inv, FreeGroup.lift_apply_of, four] using e
  · intro x y z
    let u := cm X Y ^ 3
    simpa only [Commute, SemiconjBy, u, cm, X, Y, Z, map_pow, map_mul, map_inv,
        FreeGroup.lift_apply_of, four] using
      transferEq h (u * Z) (Z * u) (fun a => by
        simp only [u, cm, map_pow, map_mul, map_inv]
        exact (l.cubeCent (FreeGroup.lift a X) (FreeGroup.lift a Y)
          (FreeGroup.lift a Z)).eq) (four x y z z)
  · intro x y z w
    let u := tr X Y Z
    simpa only [Commute, SemiconjBy, u, tr, cm, X, Y, Z, W, map_mul, map_inv,
        FreeGroup.lift_apply_of, four] using
      transferEq h (u * W) (W * u) (fun a => by
        simp only [u, tr, cm, map_mul, map_inv]
        exact (l.cent (FreeGroup.lift a X) (FreeGroup.lift a Y)
          (FreeGroup.lift a Z) (FreeGroup.lift a W)).eq) (four x y z w)
  · intro x y z
    have e := transferEq h (tr X Y Z ^ 3) 1 (fun a => by
      simp only [tr, cm, map_pow, map_mul, map_inv, map_one]
      exact l.exp (FreeGroup.lift a X) (FreeGroup.lift a Y)
        (FreeGroup.lift a Z)) (four x y z z)
    simpa only [tr, cm, X, Y, Z, map_pow, map_mul, map_inv, map_one,
        FreeGroup.lift_apply_of, four] using e
  · intro x y z w
    simpa only [tr, cm, X, Y, Z, W, map_mul, map_inv, FreeGroup.lift_apply_of, four] using
      transferEq h (tr (X * Y) Z W) (tr X Z W * tr Y Z W) (fun a => by
        simp only [tr, cm, map_mul, map_inv]
        exact l.mul (FreeGroup.lift a X) (FreeGroup.lift a Y)
          (FreeGroup.lift a Z) (FreeGroup.lift a W)) (four x y z w)
  · intro x y z
    simpa only [tr, cm, X, Y, Z, map_mul, map_inv, FreeGroup.lift_apply_of, four] using
      transferEq h (tr Y X Z) (tr X Y Z)⁻¹ (fun a => by
        simp only [tr, cm, map_mul, map_inv]
        exact l.swap (FreeGroup.lift a X) (FreeGroup.lift a Y)
          (FreeGroup.lift a Z)) (four x y z z)
  · intro x y z
    simpa only [tr, cm, X, Y, Z, map_mul, map_inv, FreeGroup.lift_apply_of, four] using
      transferEq h (tr Y Z X) (tr X Y Z) (fun a => by
        simp only [tr, cm, map_mul, map_inv]
        exact l.rot (FreeGroup.lift a X) (FreeGroup.lift a Y)
          (FreeGroup.lift a Z)) (four x y z z)

/-- Lift a substitution through a surjection, then evaluate the word. -/
private theorem surj_inVar (f : G →* H) (hf : Function.Surjective f) : InVar G H := by
  intro w hw b
  choose a ha using fun i => hf (b i)
  have he : f.comp (FreeGroup.lift a) = FreeGroup.lift b := by
    ext i
    simp [ha]
  rw [← he, MonoidHom.comp_apply, hw, map_one]

theorem Laws.push (l : Laws G) (f : G →* H) (hf : Function.Surjective f) : Laws H :=
  l.of_inVar (surj_inVar f hf)

theorem image_inVar (f : G →* H) : InVar G f.range := by
  apply surj_inVar f.rangeRestrict
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

end K2014

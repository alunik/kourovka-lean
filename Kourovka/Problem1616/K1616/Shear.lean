import K1616.Defs

/-!
# Left Engel property of the elementary factors

We filter the left regular representation by elements annihilated by all
words of a given length in x and y, where y is the conjugate of x by g.
This allows the Engel length to depend on g.
-/

namespace K1616
namespace Shear

variable {R : Type} [Ring R]

/-- All words of length n in x and y kill z by left multiplication. -/
private def Layer (x y : R) : ℕ → R → Prop
  | 0, z => z = 0
  | n + 1, z => Layer x y n (x * z) ∧ Layer x y n (y * z)

variable {x y : R}

private lemma layer_zero (x y : R) (n : ℕ) : Layer x y n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Layer, mul_zero, mul_zero]; exact ⟨ih, ih⟩

private lemma layer_sub {n : ℕ} {u v : R} (hu : Layer x y n u)
    (hv : Layer x y n v) : Layer x y n (u - v) := by
  induction n generalizing u v with
  | zero =>
    change u = 0 at hu
    change v = 0 at hv
    rw [hu, hv, sub_self]
    exact layer_zero _ _ _
  | succ n ih =>
    rw [Layer] at hu hv ⊢
    rw [mul_sub, mul_sub]
    exact ⟨ih hu.1 hv.1, ih hu.2 hv.2⟩

private lemma raise_layer {n : ℕ} {z : R} (hz : Layer x y n z) :
    Layer x y (n + 1) z := by
  induction n generalizing z with
  | zero =>
    change z = 0 at hz
    rw [hz]
    exact layer_zero _ _ _
  | succ n ih =>
    rw [Layer] at hz ⊢
    exact ⟨ih hz.1, ih hz.2⟩

private lemma raise_layers {n : ℕ} {z : R} (hz : Layer x y n z) (k : ℕ) :
    Layer x y (n + k) z := by
  induction k with
  | zero => exact hz
  | succ k ih => exact raise_layer ih

/-- When x kills z, the only word needing a check at length 2n is (xy)^n. -/
private lemma alternating (hx : x * x = 0) (hy : y * y = 0) {n : ℕ} {z : R}
    (hz : x * z = 0) (hp : (x * y) ^ n * z = 0) : Layer x y (n + n) z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_mul] at hp
    exact hp
  | succ n ih =>
    rw [show n.succ + n.succ = n + n + 1 + 1 by omega, Layer, hz]
    refine ⟨layer_zero _ _ _, ?_⟩
    rw [Layer, ← mul_assoc y y, hy, zero_mul]
    refine ⟨ih ?_ ?_, layer_zero _ _ _⟩
    · rw [← mul_assoc x x, hx, zero_mul]
    · rw [← mul_assoc x y, ← mul_assoc, ← pow_succ]
      exact hp

private lemma layer_one (hx : x * x = 0) (hy : y * y = 0) {n : ℕ}
    (hp : (x * y) ^ n = 0) : Layer x y (n + n + 1 + 1) 1 := by
  rw [Layer, mul_one, mul_one]
  constructor
  · exact raise_layer (alternating hx hy hx (by rw [hp, zero_mul]))
  · rw [Layer, hy]
    refine ⟨alternating hx hy ?_ ?_, layer_zero _ _ _⟩
    · rw [← mul_assoc, hx, zero_mul]
    · rw [hp, zero_mul]

/-- The difference between a and the identity lowers the filtration by k+1. -/
private def Drops (x y : R) (k : ℕ) (a : R) : Prop :=
  ∀ (n : ℕ) (z : R), Layer x y (n + k + 1) z → Layer x y n ((a - 1) * z)

private lemma inverse_preserves {a b : R} {k : ℕ} (hba : b * a = 1)
    (ha : Drops x y k a) (n : ℕ) (z : R) (hz : Layer x y n z) :
    Layer x y n (b * z) := by
  induction n generalizing z with
  | zero =>
    change z = 0 at hz
    rw [hz, mul_zero]
    exact layer_zero _ _ _
  | succ n ih =>
    have hz' : Layer x y (n + k + 1) z := by
      rw [show n + k + 1 = n + 1 + k by omega]
      exact raise_layers hz k
    have hsub := ih _ (ha n z hz')
    rw [← mul_assoc, mul_sub, hba, mul_one, sub_mul, one_mul] at hsub
    have hd := layer_sub hz (raise_layer hsub)
    rw [sub_sub_cancel] at hd
    exact hd

variable {G : Type} [Group G]

private lemma left_inverse (ρ : G →* R) (a : G) : ρ (a⁻¹) * ρ a = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

private lemma commutator_drop (ρ : G →* R) {a h : G} (hh : ρ h = 1 + x)
    {k : ℕ} (ha : Drops x y k (ρ a)) :
    Drops x y (k + 1) (ρ (a⁻¹ * h⁻¹ * a * h)) := by
  have hb : Drops x y 0 (ρ h) := by
    intro n z hz
    rw [hh, add_sub_cancel_left]
    rw [Nat.add_zero, Layer] at hz
    exact hz.1
  have e : (ρ a - 1) * x - x * (ρ a - 1) = ρ a * ρ h - ρ h * ρ a := by
    rw [hh]
    noncomm_ring
  have comm : ρ (a⁻¹ * h⁻¹ * a * h) - 1 =
      ρ (a⁻¹) * (ρ (h⁻¹) * ((ρ a - 1) * x - x * (ρ a - 1))) := by
    rw [e, mul_sub (ρ (h⁻¹)), ← mul_assoc (ρ (h⁻¹)) (ρ h), left_inverse,
      one_mul, mul_sub (ρ (a⁻¹)), left_inverse]
    simp only [map_mul, mul_assoc]
  intro n z hz
  rw [comm, mul_assoc, mul_assoc]
  apply inverse_preserves (left_inverse ρ a) ha
  apply inverse_preserves (left_inverse ρ h) hb
  rw [sub_mul, mul_assoc, mul_assoc]
  have hz' : Layer x y (n + 1 + k + 1) z := by
    rw [show n + 1 + k + 1 = n + (k + 1) + 1 by omega]
    exact hz
  have hleft := ha (n + 1) z hz'
  rw [Layer] at hleft
  rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega, Layer] at hz
  exact layer_sub (ha n _ hz.1) hleft.1

private lemma first_drop (ρ : G →* R) (g h : G) (hh : ρ h = 1 + x)
    (hc : ρ (g⁻¹ * h * g) = 1 + y) (hy : y * y = 0) :
    Drops x y 0 (ρ (iter g h 1)) := by
  have hiy : ρ ((g⁻¹ * h * g)⁻¹) = 1 - y := by
    have prod : ρ (g⁻¹ * h * g) * (1 - y) = 1 := by
      rw [hc, add_mul, one_mul, mul_sub, mul_one, hy, sub_zero, sub_add_cancel]
    calc
      _ = ρ ((g⁻¹ * h * g)⁻¹) * (ρ (g⁻¹ * h * g) * (1 - y)) := by
        rw [prod, mul_one]
      _ = 1 - y := by rw [← mul_assoc, left_inverse, one_mul]
  have first : iter g h 1 = (g⁻¹ * h * g)⁻¹ * h := by
    rw [iter, iter, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc (g⁻¹) (h⁻¹)]
  intro n z hz
  rw [Nat.add_zero, Layer] at hz
  have hxz := raise_layer hz.1
  rw [Layer] at hxz
  rw [first, map_mul, hiy, hh,
    show ((1 - y) * (1 + x) - 1) * z = (x * z - y * z) - y * (x * z) by noncomm_ring]
  exact layer_sub (layer_sub hz.1 hz.2) hxz.2

private lemma eventually_trivial (ρ : G →* R) (inj : Function.Injective ρ)
    (g h : G) (hh : ρ h = 1 + x) (hx : x * x = 0)
    (hnil : IsNilpotent (x * (ρ (g⁻¹) * x * ρ g))) :
    ∃ n : ℕ, iter g h n = 1 := by
  let y := ρ (g⁻¹) * x * ρ g
  have hy : y * y = 0 := by
    simp only [y, mul_assoc]
    rw [← mul_assoc (ρ g) (ρ (g⁻¹)), ← map_mul, mul_inv_cancel, map_one, one_mul,
      ← mul_assoc x x, hx, zero_mul, mul_zero]
  have hc : ρ (g⁻¹ * h * g) = 1 + y := by
    rw [map_mul, map_mul, hh, mul_add, mul_one, add_mul, left_inverse]
  have hd : ∀ k : ℕ, Drops x y k (ρ (iter g h (k + 1))) := by
    intro k
    induction k with
    | zero => exact first_drop ρ g h hh hc hy
    | succ k ih =>
      rw [iter]
      exact commutator_drop ρ hh ih
  obtain ⟨m, hm⟩ := hnil
  have hz := layer_one hx hy hm
  have he := hd (m + m + 1) 0 1 (by rw [zero_add]; exact hz)
  rw [Layer, mul_one, sub_eq_zero] at he
  exact ⟨m + m + 1 + 1, inj (he.trans (map_one ρ).symm)⟩

private lemma alternating_matrices {S : Type} [Ring S] (i j : Fin 3)
    (V U : Matrix (Fin 3) (Fin 3) S) (hn : IsNilpotent (V j i * U j i)) :
    IsNilpotent (Matrix.single i j 1 * (V * Matrix.single i j 1 * U)) := by
  let x : Matrix (Fin 3) (Fin 3) S := Matrix.single i j 1
  let P := x * (V * x * U)
  have hp : P = Matrix.single i j (V j i) * U := by
    dsimp only [P, x]
    rw [← mul_assoc, ← mul_assoc, Matrix.single_mul_mul_single, one_mul, mul_one]
  have pow : ∀ n : ℕ, P ^ n * x = Matrix.single i j ((V j i * U j i) ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul, pow_zero]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, hp, Matrix.single_mul_mul_single, pow_succ']
  obtain ⟨n, hzero⟩ := hn
  refine ⟨n + 1, ?_⟩
  change P ^ (n + 1) = 0
  rw [pow_succ]
  change P ^ n * (x * (V * x * U)) = 0
  rw [← mul_assoc, pow n, hzero, Matrix.single_zero, zero_mul]

end Shear

/-- An elementary shear is left Engel if the indicated entry products are nilpotent. -/
theorem shear {S G : Type} [Ring S] [Group G]
    (ρ : G →* Matrix (Fin 3) (Fin 3) S) (inj : Function.Injective ρ)
    (i j : Fin 3) (hij : i ≠ j) (h : G) (hh : ρ h = 1 + Matrix.single i j 1)
    (nil : ∀ g : G, IsNilpotent (ρ (g⁻¹) j i * ρ g j i)) : LeftEngel h := by
  intro g
  exact Shear.eventually_trivial ρ inj g h hh
    (Matrix.single_mul_single_of_ne (1 : S) i j i hij.symm 1)
    (Shear.alternating_matrices i j (ρ (g⁻¹)) (ρ g) (nil g))

end K1616

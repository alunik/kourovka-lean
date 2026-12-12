import K1616.Order
import K1616.Shear
import K1616.Trajectory

/-!
# From the graded algebra to the group

Use all invertible matrices that reduce, along with their inverses, to upper
unitriangular form under the constant term map. This group contains the
three generators used in the commutator argument.
-/

noncomputable section
namespace K1616
namespace Assembly

open Trajectory

variable {S : Type} [Ring S]

private def Upper (f : S →+* S) (A : M S) : Prop :=
  ∀ i j, j ≤ i → f (A i j) = if i = j then 1 else 0

private lemma upper_one (f : S →+* S) : Upper f 1 := by
  intro i j _
  rw [Matrix.one_apply]
  split <;> simp

private lemma upper_mul {f : S →+* S} {A B : M S} (ha : Upper f A) (hb : Upper f B) :
    Upper f (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply, map_sum, Finset.sum_eq_single i]
  · rw [map_mul, ha i i le_rfl, ite_eq_left rfl, one_mul, hb i j hji]
  · intro k _ hki
    rw [map_mul]
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [ha i k hlt.le, ite_eq_right hki.symm, zero_mul]
    · have hjk := lt_of_le_of_lt hji hgt
      rw [hb k j hjk.le, ite_eq_right hjk.ne', mul_zero]
  · simp

private def groupOf (f : S →+* S) : Subgroup (M S)ˣ where
  carrier := {u | Upper f u.val ∧ Upper f u.inv}
  one_mem' := ⟨upper_one f, upper_one f⟩
  mul_mem' ha hb := ⟨upper_mul ha.1 hb.1, upper_mul hb.2 ha.2⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩

private def rep (f : S →+* S) : groupOf f →* M S :=
  (Units.coeHom _).comp (groupOf f).subtype

private lemma rep_inj (f : S →+* S) : Function.Injective (rep f) :=
  fun _ _ e => Subtype.ext (Units.ext e)

private lemma triangular {f : S →+* S} (g : groupOf f) : Upper f (rep f g) := g.property.1

private def elementary (f : S →+* S) (i j : Fin 3) (hij : i < j) : groupOf f := by
  let x : M S := Matrix.single i j 1
  have hx : x * x = 0 := Matrix.single_mul_single_of_ne (1 : S) i j i hij.ne' 1
  have hz (k l : Fin 3) (hl : l ≤ k) : x k l = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact (not_le_of_gt hij) hl
  refine ⟨⟨1 + x, 1 - x, ?_, ?_⟩, ?_, ?_⟩
  · rw [add_mul, one_mul, mul_sub, mul_one, hx, sub_zero, sub_add_cancel]
  · rw [sub_mul, one_mul, mul_add, mul_one, hx, add_zero, add_sub_cancel_right]
  · change Upper f (1 + x)
    intro k l hl
    rw [Matrix.add_apply, hz k l hl, add_zero]
    exact upper_one f k l hl
  · change Upper f (1 - x)
    intro k l hl
    rw [Matrix.sub_apply, hz k l hl, sub_zero]
    exact upper_one f k l hl

private lemma elementary_engel {f : S →+* S} (nil : ∀ a, f a = 0 → IsNilpotent a)
    (i j : Fin 3) (hij : i < j) : LeftEngel (elementary f i j hij) := by
  apply shear (rep f) (rep_inj f) i j hij.ne _ rfl
  intro g
  apply nil
  rw [map_mul, triangular g j i hij.le, ite_eq_right hij.ne', mul_zero]

private lemma product (f : S →+* S) :
    rep f (elementary f 1 2 (by decide) * elementary f 0 1 (by decide)) =
      !![1,1,0; 0,1,1; 0,0,1] := by
  rw [map_mul]
  change ((1 : M S) + Matrix.single 1 2 1) * ((1 : M S) + Matrix.single 0 1 1) = _
  rw [add_mul, one_mul, mul_add, mul_one,
    Matrix.single_mul_single_of_ne (1 : S) (1 : Fin 3) 2 0 (by decide) 1, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private def start (f : S →+* S) (x y : S) (hx : f x = 0) (hy : f y = 0) : groupOf f := by
  refine ⟨⟨initial x y, initialInv x y, initial_inverse x y, ?_⟩, ?_, ?_⟩
  · simp [initial, initialInv, Matrix.one_fin_three]
  · change Upper f (initial x y)
    intro i j _
    fin_cases i <;> fin_cases j <;> simp [initial, hx, hy]
  · change Upper f (initialInv x y)
    intro i j _
    fin_cases i <;> fin_cases j <;> simp [initialInv, hx, hy]

end Assembly

open Assembly in
/-- The two shears are left Engel in a bi-ordered group and their product fails
the Engel condition on the explicit initial matrix. -/
theorem assemble (S : Type) [Ring S] [Algebra ℚ S] (σ : S →+* Polynomial S)
    (faith : Function.Injective σ) (nil : ∀ a, (σ a).coeff 0 = 0 → IsNilpotent a)
    (x y : S) (hx : σ x = Polynomial.monomial 1 x) (hy : σ y = Polynomial.monomial 1 y)
    (hw : ∀ n, x * FreeMonoid.lift (fun c : Bool => if c then y else x) (foldW n true) ≠ 0) :
    Answer := by
  let f := Polynomial.constantCoeff.comp σ
  have fx : f x = 0 := by
    change (σ x).coeff 0 = 0
    simp [hx, Polynomial.coeff_monomial]
  have fy : f y = 0 := by
    change (σ y).coeff 0 = 0
    simp [hy, Polynomial.coeff_monomial]
  obtain ⟨ord, inv⟩ := biOrder (rep f) (rep_inj f) σ faith (fun g => triangular g)
  let r := elementary f 1 2 (by decide)
  let s := elementary f 0 1 (by decide)
  let t := start f x y fx fy
  refine ⟨groupOf f, inferInstance, ord, inv, r, s,
    elementary_engel (f := f) nil 1 2 (by decide),
    elementary_engel (f := f) nil 0 1 (by decide), ?_⟩
  apply trajectory (rep f) (r * s * t) (r * s) x y σ hx hy hw (product f)
  rw [map_mul]
  rfl

end K1616

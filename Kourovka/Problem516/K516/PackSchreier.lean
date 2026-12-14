import K516.PackBasic

/-! Read the m + 1 loops of the cyclic Schreier graph. At every point of the
cycle the universal reading reconstructs the original word up to a change of basepoint. -/

noncomputable section
namespace K516.Pack

open scoped Fin.NatCast
variable {m : ℕ} [NeZero m] {A : Type} [Group A]

abbrev Q (m : ℕ) := FreeGroup (Fin (m + 1))

def read (a : Fin (m + 1) → A) : F →* Blocks m A :=
  FreeGroup.lift fun b : Bool => if b then rotation a else lamps a

theorem read_x (a : Fin (m + 1) → A) : read a x = lamps a := by simp [read,x]
theorem read_y (a : Fin (m + 1) → A) : read a y = rotation a := by simp [read,y]

theorem rotation_pow (a : Fin (m + 1) → A) (j : ℕ) :
    ((rotation a ^ j).right).toAdd = (j : Fin m) := by
  change (SemidirectProduct.rightHom (rotation a ^ j)).toAdd = _
  rw [map_pow, toAdd_pow]
  change j • (1 : Fin m) = _
  simp

private theorem rotation_value (a : Fin (m + 1) → A) (j : ℕ) (hj : j ≤ m) :
    (rotation a ^ j).left 0 = if j = m then a (Fin.last m) else 1 := by
  induction j with
  | zero =>
    rw [pow_zero, ite_eq_right (NeZero.ne m).symm]
    rfl
  | succ j ih =>
    have lt : j < m := hj
    rw [pow_succ, SemidirectProduct.mul_left, Pi.mul_apply, act_apply,
      ih lt.le, ite_eq_right lt.ne, one_mul, rotation_pow, zero_add]
    change (if (j : Fin m).val + 1 = m then a (Fin.last m) else 1) = _
    rw [Fin.val_natCast, Nat.mod_eq_of_lt lt]

theorem conj_value (s t : Blocks m A) (ht : t.right = 1) (i : Fin m) :
    (s * t * s⁻¹).left i = s.left i * t.left (i + s.right.toAdd) * (s.left i)⁻¹ := by
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, ht]

/-- The m conjugates of x and the single closing loop y^m. -/
def basis (m : ℕ) : Q m →* F :=
  FreeGroup.lift (Fin.lastCases (motive := fun _ => F) (y ^ m)
    (fun i => y ^ i.val * x * (y ^ i.val)⁻¹))

omit [NeZero m] in
theorem basis_castSucc (i : Fin m) :
    basis m (FreeGroup.of i.castSucc) = y ^ i.val * x * (y ^ i.val)⁻¹ := by
  simp [basis]

omit [NeZero m] in
theorem basis_last : basis m (FreeGroup.of (Fin.last m)) = y ^ m := by
  simp [basis]

theorem read_right (a : Fin (m + 1) → A) (z : Q m) : (read a (basis m z)).right = 1 := by
  have e : SemidirectProduct.rightHom.comp ((read a).comp (basis m)) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, basis_last, map_pow, read_y]
      apply Multiplicative.toAdd.injective
      change (rotation a ^ m).right.toAdd = 0
      rw [rotation_pow, Fin.natCast_self]
    | cast i =>
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, basis_castSucc,
        map_mul (read a), map_mul (read a), map_inv (read a), read_x]
      change ((_ * lamps a * _ : Blocks m A)).right = 1
      simp [lamps, -SemidirectProduct.mk_eq_inl_mul_inr]
  exact DFunLike.congr_fun e z

def coord (a : Fin (m + 1) → A) (i : Fin m) : Q m →* A where
  toFun z := (read a (basis m z)).left i
  map_one' := by simp
  map_mul' := by
    intro z w
    simp only [map_mul, SemidirectProduct.mul_left, read_right, map_one, MulAut.one_apply, Pi.mul_apply]

/-- The first coordinate of the loop system records exactly the original tuple. -/
theorem coord_zero (a : Fin (m + 1) → A) : coord a 0 = FreeGroup.lift a := by
  apply FreeGroup.ext_hom
  intro i
  rw [FreeGroup.lift_apply_of]
  change (read a (basis m (FreeGroup.of i))).left 0 = a i
  induction i using Fin.lastCases with
  | last =>
    rw [basis_last, map_pow, read_y, rotation_value a m le_rfl, ite_eq_left rfl]
  | cast i =>
    rw [basis_castSucc, map_mul, map_mul, map_inv, map_pow, read_x, read_y,
      conj_value _ _ (by rfl), rotation_value _ _ i.isLt.le, ite_eq_right i.isLt.ne,
      rotation_pow, zero_add, Fin.natCast_eq_mk i.isLt, one_mul, inv_one, mul_one]
    rfl

def universal (m : ℕ) [NeZero m] : F →* Blocks m (Q m) :=
  read (FreeGroup.of : Fin (m + 1) → Q m)

theorem universal_eval (a : Fin (m + 1) → A) :
    (map m (FreeGroup.lift a)).comp (universal m) = read a := by
  apply FreeGroup.ext_hom
  intro b
  cases b
  · change map m (FreeGroup.lift a) (read _ x) = read a x
    rw [read_x,read_x]
    refine SemidirectProduct.ext ?_ rfl
    funext i
    exact FreeGroup.lift_apply_of
  · change map m (FreeGroup.lift a) (read _ y) = read a y
    rw [read_y,read_y]
    refine SemidirectProduct.ext ?_ rfl
    funext i
    change FreeGroup.lift a (if i.val + 1 = m then FreeGroup.of (Fin.last m) else 1) = _
    split
    · rename_i h
      simp [rotation,h,-SemidirectProduct.mk_eq_inl_mul_inr]
    · rename_i h
      simp [rotation,h,-SemidirectProduct.mk_eq_inl_mul_inr]

private def twisted (m : ℕ) [NeZero m] : F →* Blocks m F where
  toFun z := ⟨fun i => y ^ i.val * z * (y ^ (i + (universal m z).right.toAdd).val)⁻¹,
    (universal m z).right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext i
      simp
    · simp
  map_mul' := by
    intro u v
    apply SemidirectProduct.ext
    · funext i
      simp [SemidirectProduct.mul_left, mul_assoc, add_assoc]
    · simp

private theorem last_value (i : Fin m) :
    (if i.val + 1 = m then y ^ m else 1) = y ^ i.val * y * (y ^ (i + 1).val)⁻¹ := by
  rw [← pow_succ]
  by_cases h : i.val + 1 = m
  · have hz : i + 1 = (0 : Fin m) := by
      calc
        i + 1 = ((i.val + 1 : ℕ) : Fin m) := by
          rw [Nat.cast_add, Nat.cast_one, Fin.natCast_eq_mk i.isLt]
        _ = 0 := by rw [h, Fin.natCast_self]
    rw [ite_eq_left h, hz, h]
    simp
  · have lt : i.val + 1 < m := by omega
    rw [ite_eq_right h, Fin.val_add_one_of_lt' lt, mul_inv_cancel]

private theorem reconstruction (m : ℕ) [NeZero m] :
    (map m (basis m)).comp (universal m) = twisted m := by
  apply FreeGroup.ext_hom
  intro b
  refine SemidirectProduct.ext ?_ rfl
  funext i
  let a : Fin (m + 1) → Q m := FreeGroup.of
  cases b
  · change basis m ((read a x).left i) =
      y ^ i.val * x * (y ^ (i + (read a x).right.toAdd).val)⁻¹
    rw [read_x]
    change basis m (FreeGroup.of i.castSucc) =
      y ^ i.val * x * (y ^ (i + 0).val)⁻¹
    rw [add_zero, basis_castSucc]
  · change basis m ((read a y).left i) =
      y ^ i.val * y * (y ^ (i + (read a y).right.toAdd).val)⁻¹
    rw [read_y]
    change basis m (if i.val + 1 = m then FreeGroup.of (Fin.last m) else 1) =
      y ^ i.val * y * (y ^ (i + 1).val)⁻¹
    rw [apply_ite (basis m), basis_last, map_one, last_value]

theorem recover {z : F} (h : (universal m z).right = 1) :
    basis m ((universal m z).left 0) = z := by
  have e := congrArg (fun t : Blocks m F => t.left 0)
    (DFunLike.congr_fun (reconstruction m) z)
  change basis m ((universal m z).left 0) =
    y ^ (0 : Fin m).val * z * (y ^ (0 + (universal m z).right.toAdd).val)⁻¹ at e
  simpa [h] using e

theorem universal_injective (m : ℕ) [NeZero m] : Function.Injective (universal m) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  have h := recover (z := z) (m := m) (by rw [hz]; rfl)
  rw [← h, hz]
  exact map_one _

theorem basis_injective (m : ℕ) [NeZero m] : Function.Injective (basis m) := by
  let a : Fin (m + 1) → Q m := FreeGroup.of
  have e : coord a 0 = MonoidHom.id _ := by
    rw [coord_zero]
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  intro u v h
  have h' : coord a 0 u = coord a 0 v := congrArg (fun z => (read a z).left 0) h
  rw [e] at h'
  exact h'

/-- A relation in block zero moves to any prescribed block by conjugating the loop.
Reconstruction returns that conjugate to the same free group on m + 1 letters. -/
theorem faithful_zero (a : Fin (m + 1) → A) {i : Fin m}
    (hi : Function.Injective (coord a i)) : Function.Injective (FreeGroup.lift a) := by
  rw [← coord_zero]
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  let t := (y ^ i.val)⁻¹
  let z := t * basis m w * t⁻¹
  have hu : (universal m (basis m w)).right = 1 :=
    read_right (FreeGroup.of : Fin (m + 1) → Q m) w
  have hr : (universal m z).right = 1 := by simp [z,hu]
  let r := (universal m z).left 0
  have e : basis m r = z := recover hr
  have ht : i + (read a t).right.toAdd = 0 := by
    unfold t
    rw [map_inv, map_pow, read_y, SemidirectProduct.inv_right, toAdd_inv,
      rotation_pow, Fin.natCast_eq_mk i.isLt]
    exact add_neg_cancel _
  have he : coord a i r = 1 := by
    change (read a (basis m r)).left i = 1
    rw [e]
    unfold z
    rw [map_mul, map_mul, map_inv (read a) t, conj_value _ _ (read_right a w), ht]
    change (read a t).left i * coord a 0 w * ((read a t).left i)⁻¹ = 1
    rw [hw, mul_one, mul_inv_cancel]
  have hr' : r = 1 := hi (he.trans (map_one _).symm)
  have hz : z = 1 := by rw [← e, hr', map_one]
  have hw' : basis m w = 1 :=
    (MulAut.conj t).injective (hz.trans (map_one (MulAut.conj t)).symm)
  exact basis_injective m (hw'.trans (map_one _).symm)

end K516.Pack

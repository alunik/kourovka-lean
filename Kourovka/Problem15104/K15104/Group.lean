import K15104.Data

/-! Left translations preserve the functions that change sign on multiplying by z.
The same group operations work over the integers and their finite quotients. -/
set_option autoImplicit false
namespace K15104

@[ext] structure Aff (A : Type) [AddCommGroup A] where
  lin : H
  vec : H → A
  odd : ∀ h, vec (H.z * h) = -vec h

namespace Aff
variable {A : Type} [AddCommGroup A]

private theorem shift (a h : H) : a * (H.z * h) = H.z * (a * h) := by
  rw [← mul_assoc, ← H.central a, mul_assoc]

instance : One (Aff A) := ⟨⟨1, fun _ => 0, by simp⟩⟩
instance : Mul (Aff A) := ⟨fun x y =>
  ⟨x.lin * y.lin, fun h => x.vec h + y.vec (x.lin⁻¹ * h), by
    intro h
    rw [x.odd, shift, y.odd, neg_add]⟩⟩
instance : Inv (Aff A) := ⟨fun x =>
  ⟨x.lin⁻¹, fun h => -x.vec (x.lin * h), by
    intro h
    rw [shift, x.odd]⟩⟩

@[simp] lemma lin_one : (1 : Aff A).lin = 1 := rfl
@[simp] lemma lin_mul (x y : Aff A) : (x * y).lin = x.lin * y.lin := rfl
@[simp] lemma lin_inv (x : Aff A) : (x⁻¹).lin = x.lin⁻¹ := rfl
@[simp] lemma vec_one (h : H) : (1 : Aff A).vec h = 0 := rfl
@[simp] lemma vec_mul (x y : Aff A) (h : H) :
    (x * y).vec h = x.vec h + y.vec (x.lin⁻¹ * h) := rfl
@[simp] lemma vec_inv (x : Aff A) (h : H) :
    (x⁻¹).vec h = -x.vec (x.lin * h) := rfl

instance : Group (Aff A) where
  mul_assoc := by
    intro x y z
    apply Aff.ext
    · simp [mul_assoc]
    · funext h
      simp [mul_assoc, add_assoc]
  one_mul := by
    intro x
    apply Aff.ext
    · simp
    · funext h; simp
  mul_one := by
    intro x
    apply Aff.ext
    · simp
    · funext h; simp
  inv_mul_cancel := by
    intro x
    apply Aff.ext
    · simp
    · funext h; simp

def proj : Aff A →* H where
  toFun := lin
  map_one' := rfl
  map_mul' _ _ := rfl

def sectionHom : H →* Aff A where
  toFun h := ⟨h, fun _ => 0, by simp⟩
  map_one' := rfl
  map_mul' := by
    intro a b
    apply Aff.ext
    · rfl
    · funext h
      exact (zero_add 0).symm

instance [Finite A] : Finite (Aff A) :=
  Finite.of_injective (fun x : Aff A => (x.lin, x.vec))
    (fun _ _ h => Aff.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def reduce (m : ℕ) : Aff ℤ →* Aff (ZMod m) where
  toFun x := ⟨x.lin, fun h => x.vec h, by intro h; rw [x.odd, Int.cast_neg]⟩
  map_one' := by
    apply Aff.ext
    · rfl
    · funext h; exact Int.cast_zero
  map_mul' := by
    intro a b
    apply Aff.ext
    · rfl
    · funext h; exact Int.cast_add _ _

theorem residual : Group.ResiduallyFinite (Aff ℤ) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  by_cases h : x.lin = 1
  · have hex : ∃ t, x.vec t ≠ 0 := by
      by_contra! he
      exact hx (Aff.ext h (funext he))
    obtain ⟨t, ht⟩ := hex
    let m := (x.vec t).natAbs + 1
    have : NeZero m := ⟨Nat.succ_ne_zero _⟩
    refine ⟨Aff (ZMod m), inferInstance, inferInstance, reduce m, ?_⟩
    intro he
    have hz : (x.vec t : ZMod m) = 0 := congrArg (fun y => y.vec t) he
    have hd := (CharP.intCast_eq_zero_iff (ZMod m) m _).mp hz
    have hle := Int.natAbs_le_of_dvd_ne_zero hd ht
    rw [Int.natAbs_natCast] at hle
    exact Nat.not_succ_le_self _ hle
  · exact ⟨H, inferInstance, inferInstance, proj, h⟩

end Aff
end K15104

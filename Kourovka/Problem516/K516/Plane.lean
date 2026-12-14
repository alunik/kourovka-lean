import K516.DoubleDef
import K516.Extension

/-! The two successive semidirect products have a finite graph presentation. -/
noncomputable section

namespace K516.Double

variable {P : Progressions} {G : Type} [Group G]
variable (B C : G) (bc : Commute B C)

def plane (bc : Commute B C) : D →* G where
  toFun d := B ^ d.toAdd.1 * C ^ d.toAdd.2
  map_one' := by simp
  map_mul' d e := by
    change B ^ (d.toAdd.1 + e.toAdd.1) * C ^ (d.toAdd.2 + e.toAdd.2) =
      B ^ d.toAdd.1 * C ^ d.toAdd.2 * (B ^ e.toAdd.1 * C ^ e.toAdd.2)
    rw [zpow_add,zpow_add]
    rw [mul_assoc, ← mul_assoc (B ^ e.toAdd.1), (bc.zpow_zpow _ _).eq, mul_assoc, mul_assoc]

def shadow (s : Bool) := if s then C else B
def travel (s : Bool) := if s then B else C

variable (l : Tag P → G) (hl : ∀ t, Commute (shadow B C t.2) (l t))

def translated (a : Tag P × ℤ) : G :=
  travel B C a.1.2 ^ a.2 * l a.1 * (travel B C a.1.2 ^ a.2)⁻¹

private theorem drop_factor (a b z : G) (h : Commute b z) :
    a*b*z*(a*b)⁻¹ = a*z*a⁻¹ := by
  rw [mul_inv_rev, mul_assoc a b z, ← mul_assoc _ b⁻¹, mul_assoc a, h.mul_inv_cancel]

include hl in
theorem transport (t : Tag P) (d : D) (m : ℤ) :
    translated B C l (t,m + delta P d t) =
      plane B C bc d * translated B C l (t,m) * (plane B C bc d)⁻¹ := by
  obtain ⟨i,s⟩ := t
  have h := hl (i,s)
  cases s
  · simp only [shadow, Bool.false_eq_true, ite_false] at h
    simp only [plane, MonoidHom.coe_mk, OneHom.coe_mk, translated, travel, delta,
      Bool.false_eq_true, ite_false]
    rw [add_comm m, zpow_add, (bc.zpow_zpow _ _).eq]
    have he : Commute (B ^ d.toAdd.1) (C ^ m * l (i,false) * (C ^ m)⁻¹) :=
      ((bc.zpow_zpow _ m).mul_right (h.zpow_left _)).mul_right (bc.zpow_zpow _ m).inv_right
    rw [drop_factor _ _ _ he]
    group
  · simp only [shadow, ite_true] at h
    simp only [plane, MonoidHom.coe_mk, OneHom.coe_mk, translated, travel, delta, ite_true]
    rw [add_comm m, zpow_add]
    have he : Commute (C ^ d.toAdd.2) (B ^ m * l (i,true) * (B ^ m)⁻¹) :=
      ((bc.symm.zpow_zpow _ m).mul_right (h.zpow_left _)).mul_right
        (bc.symm.zpow_zpow _ m).inv_right
    rw [drop_factor _ _ _ he]
    group

def extendJ (bc : Commute B C) (l : Tag P → G) (hl : ∀ t, Commute (shadow B C t.2) (l t)) : J P →* G :=
  SemidirectProduct.lift (FreeGroup.lift (translated B C l)) (plane B C bc) (by
    intro d
    apply FreeGroup.ext_hom
    rintro ⟨t,m⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, act_of,
      FreeGroup.lift_apply_of, MulAut.conj_apply]
    exact transport B C bc l hl t d m)

@[simp] theorem extendJ_tr (x y : ℤ) : extendJ B C bc l hl (tr P x y) = B ^ x * C ^ y := by
  rw [tr,extendJ,SemidirectProduct.lift_inr]
  rfl

@[simp] theorem extendJ_letter (t : Tag P) : extendJ B C bc l hl (letter P t) = l t := by
  simp [extendJ, letter, translated]

end K516.Double

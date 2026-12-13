import K629.ClassTwoBasic

noncomputable section
set_option autoImplicit false

namespace K629
namespace ClassTwo
universe u
variable {H : Type u} [Group H] (f : MulAut H ≃* A)
  (h : ∀ x : H, (piH f x).b = 1)
  (sur : ∀ v : V, ∃ x, piH f x = tr v)

private def flip : B :=
  ⟨{ toFun := fun v => (v.1, -v.2)
     invFun := fun v => (v.1, -v.2)
     left_inv := by intro v; simp
     right_inv := by intro v; simp
     map_add' := by intro x y; simp [add_comm] },
   Or.inr (by intro x y; change x.1 * -y.2 - -x.2 * y.1 = -ω x y; unfold ω; ring)⟩

private def shear : B :=
  ⟨{ toFun := fun v => (v.1 + v.2, v.2)
     invFun := fun v => (v.1 - v.2, v.2)
     left_inv := by intro v; simp
     right_inv := by intro v; simp
     map_add' := by intro x y; simp; abel },
   Or.inl (by intro x y; change (x.1+x.2)*y.2-x.2*(y.1+y.2) = ω x y; unfold ω; ring)⟩

private theorem flip_sq : linA flip * linA flip = 1 := by
  apply A.ext
  · simp
  · apply Subtype.ext
    apply AddEquiv.ext
    intro v
    change (v.1, - -v.2) = v
    simp

/-- A correction which is reversed by the reflection must act trivially
on lifts of the second basis vector. -/
private theorem reversed (h : ∀ x : H, (piH f x).b = 1)
    (sur : ∀ v : V, ∃ x, piH f x = tr v)
    (a : MulAut H) (ha : ∀ x, piH f (a x) = piH f x)
    (hd : f.symm (linA flip) * a = a⁻¹ * f.symm (linA flip))
    (x : H) (hx : piH f x = tr e2) : a x = x := by
  have ht := correction_tr f sur a ha
  have hd' := congrArg f hd
  rw [map_mul, map_mul, map_inv, f.apply_symm_apply, ht,
    ← mul_inv_eq_iff_eq_mul, conj_tr, ← tr_neg] at hd'
  have hz := congrArg Prod.fst (tr_inj hd')
  change (f a).v.1 = -(f a).v.1 at hz
  have hzero : (f a).v.1 = 0 :=
    (show ∀ t : F, t = -t → t = 0 by decide) _ hz
  let n := (f a).v.2.val
  have hv : n • e2 = (f a).v := by
    apply Prod.ext
    · change n • (0:F) = _
      rw [smul_zero, hzero]
    · change n • (1:F) = _
      rw [nsmul_eq_mul, mul_one]
      exact ZMod.natCast_zmod_val _
  have he : a = MulAut.conj (x^n) := by
    apply f.injective
    change f a = piH f (x ^ n)
    rw [ht, ptr f h, qpow f h, show q f x = e2 from congrArg A.v hx, hv]
  rw [he, MulAut.conj_apply, (Commute.refl x).pow_left n |>.eq, mul_inv_cancel_right]

/-- The word inside the seventh power realizes the operation
(1 + d) u (1 - d) on the translation quotient. -/
private def word (d u : MulAut H) (x : H) : H :=
  let y := u x * (u (d x))⁻¹
  y * d y

include h in
private theorem word_pow (d u : MulAut H) (hd : ∀ x, d (d x) = x) :
    ∃ p : H →* H, (∀ x, p x = (word d u x)^7) ∧ (∀ x, piH f (p x) = 1) ∧
      (∀ x, p (p x) = 1) ∧ (∀ x, d (p x) = p x) ∧ ∀ x, p (d x) = (p x)⁻¹ := by
  let _ : CommGroup ↥(Subgroup.center H) :=
    { (inferInstance : Group ↥(Subgroup.center H)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let P : H →* H := MonoidHom.mk' (fun x => x^7) (pow7 f h)
  let U : H →* Subgroup.center H :=
    P.codRestrict (Subgroup.center H) (fun x => (pker f _).mp (cen7 f h x))
  let F₁ := U.comp u.toMonoidHom
  let F₂ := U.comp (u*d).toMonoidHom
  let F₃ := U.comp (d*u).toMonoidHom
  let F₄ := U.comp (d*(u*d)).toMonoidHom
  let p : H →* H := (Subgroup.center H).subtype.comp ((F₁ * F₂⁻¹) * (F₃ * F₄⁻¹))
  have hw (x : H) : p x = (word d u x)^7 := by
    change (u x)^7 * ((u (d x))^7)⁻¹ * ((d (u x))^7 * ((d (u (d x)))^7)⁻¹) = _
    simp only [word, map_mul, map_inv, pow7 f h, inv_pow]
  have pc (x : H) : piH f (p x) = 1 := by rw [hw, cen7 f h]
  have hd' (x : H) : d (p x) = p x := by
    rw [hw, map_pow]
    let y := u x * (u (d x))⁻¹
    change (d (y * d y)) ^ 7 = (y * d y) ^ 7
    rw [map_mul, hd, pow7 f h (d y) y, pow7 f h y (d y), cent f (cen7 f h y)]
  refine ⟨p, hw, pc, ?_, hd', ?_⟩
  · intro x
    rw [hw (p x)]
    simp [word, hd']
  · intro x
    rw [hw, hw]
    let y := u x * (u (d x))⁻¹
    have hy : u (d x) * (u (d (d x)))⁻¹ = y⁻¹ := by simp [y,hd]
    change ((u (d x) * (u (d (d x)))⁻¹) * d (u (d x) * (u (d (d x)))⁻¹)) ^ 7 =
      ((y * d y) ^ 7)⁻¹
    rw [hy, map_inv, pow7 f h y⁻¹ (d y)⁻¹, inv_pow, inv_pow, pow7 f h y (d y),
      ← cent f (cen7 f h y) ((d y)^7), mul_inv_rev ((d y)^7) (y^7)]

include h sur in
private theorem firstLift : ∃ x : H, piH f x = tr (4,0) ∧ x^7 = 1 := by
  let d := f.symm (linA flip)
  let u' := f.symm (linA shear)
  have hd (x : H) : d (d x) = x := by
    have hdd : d*d = 1 := by
      unfold d
      rw [← map_mul, flip_sq, map_one]
    exact DFunLike.congr_fun hdd x
  obtain ⟨p, hw, pc, pp, dp, pd⟩ := word_pow f h d u' hd
  obtain ⟨a, ha, hai, haf⟩ := correction f p pc pp
  have he : d * a = a⁻¹ * d := by
    apply MulEquiv.ext
    intro x
    change d (a x) = a⁻¹ (d x)
    rw [ha, map_mul, hai, dp, pd, inv_inv]
  obtain ⟨x, hx⟩ := sur e2
  have hp : p x = 1 := by
    have hm := reversed f h sur a haf he x hx
    rw [ha] at hm
    exact mul_left_cancel (hm.trans (mul_one x).symm)
  refine ⟨word d u' x, ?_, (hw x).symm.trans hp⟩
  rw [ptr f h]
  congr 1
  unfold word d u'
  simp only [qmul f h, qinv f h, qact f h, show q f x = e2 from congrArg A.v hx]
  decide

end ClassTwo

open ClassTwo
universe u

theorem class_two {H : Type u} [Group H] (f : MulAut H ≃* A)
    (h : ∀ x : H, (piH f x).b = 1)
    (sur : ∀ v : V, ∃ x, piH f x = tr v)
    (trans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ b : B, b.val x = y) :
    (∀ v : V, ∃ x, piH f x = tr v ∧ x ^ 7 = 1) ∧
    ∀ z : H, piH f z = 1 → z ^ 7 = 1 → f.symm (linA negB) z = z := by
  refine ⟨?_, fix7 f h sur⟩
  intro v
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv], by simp⟩
  obtain ⟨x, hx, hx7⟩ := firstLift f h sur
  obtain ⟨b, hb⟩ := trans (4,0) v (by decide) hv
  refine ⟨f.symm (linA b) x, ?_, ?_⟩
  · rw [pnatur, f.apply_symm_apply, hx, conj_tr, linA_b, hb]
  · rw [← map_pow, hx7, map_one]

end K629

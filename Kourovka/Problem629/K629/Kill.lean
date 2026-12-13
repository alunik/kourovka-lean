import K629.Core

set_option autoImplicit false
noncomputable section
namespace K629

universe u
variable {H : Type u} [Group H]

/-- A character on the complement that kills the kernel depends only on the
linear part, which is represented in the complement for every element of H. -/
private theorem extendChar (p : H →* A) (sur : ∀ v, ∃ x, p x = tr v)
    (ξ : compD p →* Multiplicative F)
    (hξ : ∀ d, p d.val = 1 → ξ d = 1) :
    ∃ χ : H →* Multiplicative F, ∀ x (d : compD p),
      (p x).b = (p d.val).b → χ x = ξ d := by
  have agree (d e : compD p) (h : (p d.val).b = (p e.val).b) : ξ d = ξ e := by
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul]
    apply hξ
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_eq_one]
    exact A.ext ((show (p d.val).v = 0 from d.property).trans
      (show (p e.val).v = 0 from e.property).symm) h
  have lifts : ∀ x : H, ∃ d : compD p, (p d.val).b = (p x).b := by
    intro x
    obtain ⟨y,hy⟩ := sur (-(p x).v)
    have hyx : y*x ∈ compD p := by
      change (p (y*x)).v = 0
      simp [hy]
    exact ⟨⟨y*x,hyx⟩, by change (p (y*x)).b = _; simp [hy]⟩
  choose d hd using lifts
  let χ : H →* Multiplicative F :=
    { toFun := fun x => ξ (d x)
      map_one' := (agree (d 1) 1 (by rw [hd]; rfl)).trans (map_one ξ)
      map_mul' := fun x y => (agree (d (x*y)) (d x * d y) (by
        rw [hd, Subgroup.coe_mul, map_mul, map_mul, A.mul_b, A.mul_b, hd, hd])).trans
          (map_mul ξ _ _) }
  exact ⟨χ, fun x e h => agree (d x) e ((hd x).trans h)⟩

private theorem seventhPowerFaithful (c : H) (hcn : c ≠ 1) (hc7 : c^7 = 1)
    (a : Multiplicative F) (ha : c ^ a.toAdd.val = 1) : a = 1 := by
  have ho : orderOf c = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp
      (orderOf_dvd_of_pow_eq_one hc7) with h | h
    · exact (hcn (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hd := orderOf_dvd_of_pow_eq_one ha
  rw [ho] at hd
  have hv : a.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hd a.toAdd.val_lt
  have he : a.toAdd = 0 := by rw [← ZMod.natCast_zmod_val a.toAdd, hv, Nat.cast_zero]
  exact congrArg Multiplicative.ofAdd he

/-- A nonzero character of the linear quotient would produce a nonidentity
central automorphism. The inner lift of −I rules this out. -/
theorem kill_char (f : MulAut H ≃* A) (sur : ∀ v, ∃ x, piH f x = tr v)
    (hs : ∃ s, piH f s = linA negB) (c : H) (hc : piH f c = 1)
    (hcn : c ≠ 1) (hc7 : c^7 = 1) :
    ∀ ξ : compD (piH f) →* Multiplicative F,
      (∀ d, piH f d.val = 1 → ξ d = 1) → ∀ d, ξ d = 1 := by
  intro ξ hξ
  obtain ⟨χ, hχ⟩ := extendChar (piH f) sur ξ hξ
  let u (x : H) := c ^ (χ x).toAdd.val
  have hpmod (n : ℕ) : c ^ (n % 7) = c ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n 7, pow_add, pow_mul, hc7, one_pow, mul_one]
  have hu (x y : H) : u (x*y) = u x * u y := by
    unfold u
    rw [map_mul]
    change c ^ ((χ x).toAdd + (χ y).toAdd).val = _
    rw [ZMod.val_add, hpmod, pow_add]
  have hpu (x : H) : piH f (u x) = 1 := by
    unfold u
    rw [map_pow, hc, one_pow]
  have huc (x y : H) : u x * y = y * u x :=
    (Subgroup.mem_center_iff.mp ((pker f _).mp (hpu x)) y).symm
  have hu0 (x : H) (h : piH f x = 1) : u x = 1 := by
    have hzero := (hχ x 1 (by simp [h])).trans (map_one ξ)
    unfold u
    rw [hzero]
    exact pow_zero c
  let a : MulAut H :=
    { toFun := fun x => x * u x
      invFun := fun x => x * (u x)⁻¹
      left_inv := fun x => by
        dsimp only
        rw [hu, hu0 (u x) (hpu x), mul_one, mul_inv_cancel_right]
      right_inv := fun x => by
        dsimp only
        rw [hu, hu0 (u x)⁻¹ (by rw [map_inv, hpu, inv_one]), mul_one, inv_mul_cancel_right]
      map_mul' := fun x y => by
        rw [hu, ← mul_assoc, mul_assoc x y, ← huc x y, ← mul_assoc, mul_assoc] }
  have ha : a = 1 := pfix_id f sur hs a (by
    intro x
    change piH f (x * u x) = _
    rw [map_mul, hpu, mul_one])
  intro d
  rw [← hχ d.val d rfl]
  apply seventhPowerFaithful c hcn hc7
  have hd : d.val * u d.val = d.val := congrArg (fun b : MulAut H => b d.val) ha
  exact mul_left_cancel (hd.trans (mul_one _).symm)

end K629

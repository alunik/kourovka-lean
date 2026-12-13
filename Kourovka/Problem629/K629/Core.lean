import K629.Base

noncomputable section
set_option autoImplicit false
namespace K629
universe u
variable {H : Type u} [Group H]

theorem tr_neg (x : V) : tr (-x) = (tr x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← tr_add, neg_add_cancel, tr_zero]

theorem pker (f : MulAut H ≃* A) (x : H) : piH f x = 1 ↔ x ∈ Subgroup.center H := by
  change f (MulAut.conj x) = 1 ↔ _
  rw [map_eq_one_iff _ f.injective, Subgroup.mem_center_iff]
  constructor
  · intro h y
    have a := DFunLike.congr_fun h y
    change x * y * x⁻¹ = y at a
    exact ((mul_inv_eq_iff_eq_mul).mp a).symm
  · intro h
    ext y
    exact (mul_inv_eq_iff_eq_mul).mpr (h y).symm

theorem pnatur (f : MulAut H ≃* A) (a : MulAut H) (x : H) :
    piH f (a x) = f a * piH f x * (f a)⁻¹ := by
  change f (MulAut.conj (a x)) = f a * f (MulAut.conj x) * (f a)⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  apply congrArg f
  ext y
  change a x * y * (a x)⁻¹ = a (x * a.symm y * x⁻¹)
  simp

def bMap : A →* B := {toFun := A.b, map_one' := rfl, map_mul' := fun _ _ => rfl}

theorem range_tr (f : MulAut H ≃* A)
    (hn : ∃ x y : H, x * y ≠ y * x)
    (ht : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ b : B, b.val x = y)
    (v : V) : ∃ x, piH f x = tr v := by
  have aux : ∃ w : V, w ≠ 0 ∧ ∃ x, piH f x = tr w := by
    obtain ⟨x,y,hxy⟩ := hn
    have hp : piH f x ≠ 1 := fun h => hxy ((Subgroup.mem_center_iff.mp ((pker f x).mp h)) y).symm
    by_cases hb : (piH f x).b = 1
    · refine ⟨(piH f x).v, fun h => hp (A.ext h hb), x, A.ext rfl hb⟩
    have hw : ∃ z, (piH f x).b.val z ≠ z := by
      by_contra! h
      exact hb (Subtype.ext (AddEquiv.ext h))
    obtain ⟨z,hz⟩ := hw
    refine ⟨z + -((piH f x).b.val z), ?_, f.symm (tr z) x * x⁻¹, ?_⟩
    · rw [← sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm hz)
    · rw [map_mul, map_inv, pnatur, f.apply_symm_apply, mul_assoc (tr z * _), mul_assoc (tr z), ← mul_assoc (piH f x), ← tr_neg, conj_tr, map_neg, tr_add]
  by_cases h : v = 0
  · exact ⟨1, by simp [h]⟩
  obtain ⟨w,hw,x,hx⟩ := aux
  obtain ⟨b,hb⟩ := ht w v hw h
  exact ⟨f.symm (linA b) x, by rw [pnatur, f.apply_symm_apply, hx, conj_tr, linA_b, hb]⟩

theorem pfix_inner (f : MulAut H ≃* A) (sur : ∀ v, ∃ x, piH f x = tr v)
    (a : MulAut H) (ha : ∀ x, piH f (a x) = piH f x) :
    ∃ z : H, a = MulAut.conj z ∧ piH f z = tr (f a).v := by
  have hb : (f a).b = 1 := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro v
    obtain ⟨x,hx⟩ := sur v
    have h := ha x
    rw [pnatur, hx, conj_tr] at h
    exact tr_inj h
  obtain ⟨z,hz⟩ := sur (f a).v
  refine ⟨z, f.injective ?_, hz⟩
  change f a = piH f z
  rw [hz]
  exact A.ext rfl hb

theorem neg_present (f : MulAut H ≃* A) (sur : ∀ v, ∃ x, piH f x = tr v)
    (neg : ∀ (L : Subgroup B) [L.Normal], L ≠ ⊥ → negB ∈ L)
    (ht : ¬ ∀ x, (piH f x).b = 1) : ∃ s, piH f s = linA negB := by
  let p := bMap.comp (piH f)
  have hn : p.range.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ b
    refine ⟨f.symm (linA b) x, ?_⟩
    change bMap (piH f _) = b * bMap (piH f x) * b⁻¹
    rw [pnatur, f.apply_symm_apply, map_mul, map_mul, map_inv]
    rfl
  have hne : p.range ≠ ⊥ := by
    intro e
    apply ht
    intro x
    have h : p x ∈ p.range := ⟨x, rfl⟩
    rwa [e, Subgroup.mem_bot] at h
  obtain ⟨x,hx⟩ := neg p.range hne
  obtain ⟨y,hy⟩ := sur (-(piH f x).v)
  exact ⟨y*x, by rw [map_mul, hy]; exact A.ext (neg_add_cancel _) ((one_mul _).trans hx)⟩

theorem two_inj : Function.Injective (fun v : V => v + v) := by
  intro x y h
  have hh (v : V) : v+v+(v+v)+(v+v+(v+v)) = v := by
    rw [← two_smul ℕ, ← two_smul ℕ, ← two_smul ℕ]
    simp only [smul_smul]
    have a : (8:ℕ) = 7 + 1 := rfl
    change (8:ℕ) • v = v
    rw [a,add_smul,one_smul, show (7:ℕ) • v = 0 by ext <;> simp [nsmul_eq_mul, show (7 : F) = 0 by decide],zero_add]
  change x+x = y+y at h
  exact (hh x).symm.trans (by rw [h,hh])

theorem pfix_id (f : MulAut H ≃* A) (sur : ∀ v, ∃ x, piH f x = tr v)
    (hs : ∃ s, piH f s = linA negB)
    (a : MulAut H) (ha : ∀ x, piH f (a x) = piH f x) : a = 1 := by
  obtain ⟨z,hz,hv⟩ := pfix_inner f sur a ha
  obtain ⟨s,hs⟩ := hs
  have he : f a = tr (f a).v := (congrArg f hz).trans hv
  have h := ha s
  rw [pnatur, hs, he, mul_inv_eq_iff_eq_mul] at h
  have e := congrArg A.v h
  simp at e
  have ho : (f a).v = 0 := two_inj (by
    change (f a).v + (f a).v = 0 + 0
    rw [zero_add, ← eq_neg_iff_add_eq_zero] ; exact e)
  exact f.injective (by rw [he, ho, tr_zero, map_one])
end K629

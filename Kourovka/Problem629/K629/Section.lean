import K629.Pairing

set_option autoImplicit false
noncomputable section
namespace K629
universe u
variable {H : Type u} [Group H] {f : MulAut H ≃* A}

/-- The two cases use the same recipe on a different supply of lifts. -/
structure ChoiceLift (f : MulAut H ≃* A) extends Lift f where
  good : H → Prop
  one : good 1
  mul : ∀ {a b}, good a → good b → good (a*b)
  inv : ∀ {a}, good a → good a⁻¹
  conj : ∀ (d : H) {a}, good a → good (d*a*d⁻¹)
  pick : ∀ v, good (x v)
  fix : ∀ z, piH f z = 1 → good z → (f.symm (linA negB)) z = z

namespace ChoiceLift
variable (s : ChoiceLift f)

def w (v : V) : H := s.x v * (f.symm (linA negB) (s.x v))⁻¹

theorem rep (a : H) (v : V) (ha : piH f a = tr v) (hg : s.good a) :
    a * (f.symm (linA negB) a)⁻¹ = s.w v := by
  have hh := s.fix ((s.x v)⁻¹ * a)
    (by rw [map_mul,map_inv,s.px,ha,inv_mul_cancel]) (s.mul (s.inv (s.pick v)) hg)
  rw [map_mul,map_inv] at hh
  have h1 := (inv_mul_eq_iff_eq_mul.mp hh)
  unfold w
  rw [h1]
  group

theorem wzero : s.w 0 = 1 := by
  rw [← s.rep 1 0 (by rw [map_one,tr_zero]) s.one, map_one, inv_one, mul_one]

theorem pxinv (v : V) : piH f ((f.symm (linA negB) (s.x v))⁻¹) = tr v := by
  rw [map_inv,pnatur,f.apply_symm_apply,s.px,conj_tr,linA_b,negB_apply,tr_neg,inv_inv]

theorem pw (v : V) : piH f (s.w v) = tr (v+v) := by
  rw [w,map_mul,s.px,s.pxinv,tr_add]

theorem wprod (v u : V) : s.w v * s.w u = s.w (v+u) * (s.k v u)^2 := by
  let σ := f.symm (linA negB)
  have he : s.w (v+u) = s.x v * s.w u * (σ (s.x v))⁻¹ := by
    rw [← s.rep (s.x v * s.x u) (v+u) (by rw [map_mul,s.px,s.px,tr_add])
        (s.mul (s.pick v) (s.pick u)), map_mul,mul_inv_rev]
    unfold w
    dsimp only [σ]
    group
  have h := s.krep (s.pxinv v) (s.pw u)
  rw [s.kadd2, ← sq, mul_inv_eq_iff_eq_mul] at h
  have hc := ((central_of_pi (s.pk v u) (s.w u * (σ (s.x v))⁻¹)).pow_left 2).eq
  rw [he,show s.w v = s.x v * (σ (s.x v))⁻¹ from rfl,mul_assoc]
  change (σ (s.x v))⁻¹ * s.w u = _ at h
  rw [h,hc]
  simp only [mul_assoc]

theorem wconj (d : compD (piH f)) (u : V) :
    d.val * s.w u * d.val⁻¹ = s.w ((piH f d.val).b.val u) := by
  let σ := f.symm (linA negB)
  have hd : (piH f d.val).v = 0 := d.property
  have he : MulAut.conj d.val * σ = σ * MulAut.conj d.val := by
    apply f.injective
    rw [map_mul,map_mul]
    change piH f d.val * f (f.symm _) = f (f.symm _) * piH f d.val
    rw [f.apply_symm_apply]
    apply A.ext
    · simp [hd]
    · apply Subtype.ext
      apply AddEquiv.ext
      intro v
      exact map_neg ((piH f d.val).b.val) v
  have he' : d.val * σ (s.x u) * d.val⁻¹ = σ (d.val * s.x u * d.val⁻¹) :=
    DFunLike.congr_fun he (s.x u)
  rw [← s.rep (d.val * s.x u * d.val⁻¹) ((piH f d.val).b.val u) (by rw [map_mul,map_mul,map_inv,s.px,conj_tr])
      (s.conj d.val (s.pick u))]
  unfold w
  change _ = _ * (σ _)⁻¹
  rw [← he']
  dsimp only [σ]
  group

theorem wslide (d : compD (piH f)) (u : V) :
    d.val * s.w u = s.w ((piH f d.val).b.val u) * d.val :=
  mul_inv_eq_iff_eq_mul.mp (s.wconj d u)

def enc (t : V × compD (piH f)) : H := s.w t.1 * t.2.val

theorem enc_v (v : V) (d : compD (piH f)) : (piH f (s.w v * d.val)).v = v+v := by
  have hd : (piH f d.val).v = 0 := d.property
  rw [map_mul,s.pw,A.mul_v,tr_v,hd,map_zero,add_zero]

theorem enc_bij : Function.Bijective s.enc := by
  constructor
  · rintro ⟨v,d⟩ ⟨u,e⟩ h
    change s.w v * d.val = s.w u * e.val at h
    have he : v = u := two_inj (by change v+v = u+u; rw [← s.enc_v v d, h, s.enc_v])
    subst u
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro a
    obtain ⟨v,hv⟩ := (Finite.surjective_of_injective two_inj) (piH f a).v
    change v + v = _ at hv
    have hd : (s.w v)⁻¹ * a ∈ compD (piH f) := by
      change (piH f _).v = 0
      rw [map_mul,map_inv,s.pw,← tr_neg,A.mul_v,tr_v,tr_b]
      change -(v+v) + (piH f a).v = 0
      rw [hv, neg_add_cancel]
    exact ⟨(v, ⟨_,hd⟩), by simp [enc]⟩

def coord : H ≃ V × compD (piH f) := (Equiv.ofBijective s.enc s.enc_bij).symm

@[simp] theorem coord_apply (v : V) (d : compD (piH f)) :
    s.coord (s.w v * d.val) = (v,d) :=
  (Equiv.ofBijective s.enc s.enc_bij).symm_apply_apply (v,d)

end ChoiceLift
end K629

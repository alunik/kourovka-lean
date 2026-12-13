import K629.CompactAction

set_option autoImplicit false
noncomputable section
namespace K629.CompactModel

lemma z_img_v (e : K ≃ₜ* K) (t : T) : (e (z t)).v = 0 := by
  apply (central _).mp
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, (central (z t)).mpr rfl x]

def cen (e : K ≃ₜ* K) : T →+ T where
  toFun x := (e (z x)).t
  map_zero' := by change (e 1).t = 0; rw [map_one,t_one]
  map_add' x y := by rw [z_add, map_mul,t_mul,z_img_v,β_zero_left,add_zero]

lemma map_z (e : K ≃ₜ* K) (t : T) : e (z t) = z (cen e t) := K.ext (z_img_v e t) rfl

lemma cen_cont (e : K ≃ₜ* K) : Continuous (cen e) :=
  cont_t.comp (e.continuous.comp cont_z)

lemma cen_sign (e : K ≃ₜ* K) :
    (∀ x, cen e x = x) ∨ (∀ x, cen e x = -x) := by
  refine circle_sign (cen e) (cen e.symm) (cen_cont e) (cen_cont e.symm) ?_
  intro x
  apply z_inj
  rw [← map_z, ← map_z, e.symm_apply_apply]

lemma v_image (e : K ≃ₜ* K) (x : K) : (e (sec x.v)).v = (e x).v := by
  have h := congrArg (fun k => (e k).v) (sec_mul_z x)
  simpa only [map_mul, v_mul, z_img_v, add_zero] using h

def linMap (e : K ≃ₜ* K) : V ≃+ V where
  toFun x := (e (sec x)).v
  invFun x := (e.symm (sec x)).v
  left_inv x := by dsimp only; rw [v_image, e.symm_apply_apply,v_sec]
  right_inv x := by dsimp only; rw [v_image,e.apply_symm_apply,v_sec]
  map_add' x y := by
    change (e (sec (sec x * sec y).v)).v = _
    rw [v_image, map_mul,v_mul]

lemma cen_ω (e : K ≃ₜ* K) (x y : V) :
    cen e (β x y) + cen e (β x y) =
      β (linMap e x) (linMap e y) + β (linMap e x) (linMap e y) := by
  have h := congrArg e (swap (sec x) (sec y))
  rw [map_mul,map_mul,map_mul,map_z,map_add,v_sec,v_sec] at h
  exact z_inj (mul_left_cancel (h.symm.trans (swap (e (sec x)) (e (sec y)))))

lemma induced (e : K ≃ₜ* K) :
    ∃ b : B, b.val = linMap e ∧ ∀ t, ε b t = cen e t := by
  rcases cen_sign e with h|h
  · have hh (x y : V) : ω (linMap e x) (linMap e y) = ω x y := by
      apply dbl_j_inj
      simpa only [h, β] using (cen_ω e x y).symm
    refine ⟨⟨linMap e, Or.inl hh⟩, rfl, fun t => ?_⟩
    exact (ε_pos (b := ⟨linMap e, Or.inl hh⟩) hh t).trans (h t).symm
  · have hh (x y : V) : ω (linMap e x) (linMap e y) = -ω x y := by
      apply dbl_j_inj
      rw [map_neg]
      simpa only [h, β] using (cen_ω e x y).symm
    refine ⟨⟨linMap e, Or.inr hh⟩, rfl, fun t => ?_⟩
    exact (ε_neg (b := ⟨linMap e, Or.inr hh⟩) hh t).trans (h t).symm

lemma twist_add (e : K ≃ₜ* K) (x y : V) :
    (e (sec (x+y))).t = (e (sec x)).t + (e (sec y)).t := by
  obtain ⟨b, hb, he⟩ := induced e
  have heβ := ε_β b x y
  rw [he,hb] at heβ
  have h : sec x * sec y = sec (x+y) * z (β x y) := by ext <;> simp
  have k := congrArg K.t (congrArg e h)
  simp only [map_mul,t_mul,z_img_v,β_zero_right,add_zero] at k
  change (e (sec x)).t + (e (sec y)).t + β (linMap e x) (linMap e y) =
    (e (sec (x+y))).t + cen e (β x y) at k
  rw [heβ] at k
  exact add_right_cancel k.symm

lemma represented (f : V →+ T) : ∃ a : V, ∀ x, f x = β a x := by
  have ht (v : V) : (7 : ℕ) • f v = 0 := by
    rw [← map_nsmul]
    have h : (7 : ℕ) • v = 0 := by
      rw [nsmul_eq_mul, show ((7 : ℕ) : V) = 0 by decide, zero_mul]
    rw [h, map_zero]
  obtain ⟨r, hr⟩ := circle_torsion (ht e1)
  obtain ⟨s, hs⟩ := circle_torsion (ht e2)
  let a : V := (s,-r)
  let l : V →+ T := AddMonoidHom.mk' (β a) (β_right a)
  have h₁ : f e1 = l e1 := by
    change f e1 = j (ω a e1)
    simpa [j,ω,a,e1] using hr.symm
  have h₂ : f e2 = l e2 := by
    change f e2 = j (ω a e2)
    simpa [j,ω,a,e2] using hs.symm
  refine ⟨a,fun x => ?_⟩
  change f x = l x
  have hx : x = x.1.val • e1 + x.2.val • e2 := by
    apply Prod.ext <;> simp [e1,e2,nsmul_eq_mul]
  rw [hx,map_add,map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,h₁,h₂]

lemma action_surj : Function.Surjective action := by
  intro e
  obtain ⟨b,hb,he⟩ := induced e
  let f : V →+ T := AddMonoidHom.mk' (fun x => (e (sec x)).t) (twist_add e)
  obtain ⟨a,ha⟩ := represented (f.comp b.val.symm.toAddMonoidHom)
  refine ⟨⟨a,b⟩, ContinuousMulEquiv.ext fun x => ?_⟩
  have hv : b.val x.v = (e x).v := by rw [hb]; exact v_image e x
  have ht : (e (sec x.v)).t = β a (b.val x.v) := by
    change f x.v = β a (b.val x.v)
    simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply] using ha (b.val x.v)
  apply K.ext
  · exact hv
  · change ε b x.t + β a (b.val x.v) = (e x).t
    have h := congrArg (fun y => (e y).t) (sec_mul_z x)
    simp only [map_mul,t_mul,map_z,v_z,t_z,β_zero_right,add_zero] at h
    rw [he, ← ht, add_comm]
    exact h

def realization : (K ≃ₜ* K) ≃* A :=
  (MulEquiv.mk (Equiv.ofBijective action ⟨action_inj,action_surj⟩)
    (fun a b => ContinuousMulEquiv.ext (act_mul a b))).symm

end K629.CompactModel

namespace K629
open CompactModel

theorem compact_model :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K), Nonempty ((K ≃ₜ* K) ≃* A) :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨realization⟩⟩
end K629

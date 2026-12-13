import K629.Section

set_option autoImplicit false
noncomputable section
namespace K629
universe u
variable {H : Type u} [Group H] {f : MulAut H ≃* A}

def doubleV : V ≃+ V :=
  AddEquiv.ofBijective (show V →+ V from
    {toFun := fun v => v+v, map_zero' := zero_add 0,
     map_add' := fun _ _ => by abel})
    ⟨two_inj, Finite.surjective_of_injective two_inj⟩

theorem no_double (b : B) (hb : ∀ v, b.val v = v + v) : False := by
  rcases b.property with h|h
  · have e := h e1 e2
    rw [hb,hb] at e
    exact (by decide : ω (e1+e1) (e2+e2) ≠ ω e1 e2) e
  · have e := h e1 e2
    rw [hb,hb] at e
    exact (by decide : ω (e1+e1) (e2+e2) ≠ -ω e1 e2) e

namespace ChoiceLift
variable (s : ChoiceLift f)

def deltaK (v u : V) : compD (piH f) :=
  ⟨s.k v u, show (piH f (s.k v u)).v = 0 by rw [s.pk,A.one_v]⟩

theorem dk_pow (v u : V) : ∃ n : ℤ, s.deltaK v u = s.deltaK e1 e2 ^ n := by
  obtain ⟨n,hn⟩ := s.kmember v u
  exact ⟨n, Subtype.ext (by simpa [deltaK] using hn)⟩

theorem dk_double (v u : V) : s.deltaK (v+v) (u+u) = (s.deltaK v u)^4 := by
  apply Subtype.ext
  change s.k (v+v) (u+u) = (s.k v u)^4
  rw [s.kadd,s.kadd2,show (4:ℕ) = 2 + 2 from rfl, pow_add, sq]

theorem collect (v u : V) (d e : compD (piH f)) :
    s.w v * d.val * (s.w u * e.val) =
      s.w (v + (piH f d.val).b.val u) *
        ((s.deltaK v ((piH f d.val).b.val u))^2 * d * e).val := by
  rw [← mul_assoc, mul_assoc (s.w v), s.wslide, ← mul_assoc (s.w v), s.wprod]
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, deltaK, mul_assoc]

theorem extend (r : V ≃+ V) (δ : MulAut (compD (piH f)))
    (hδ : ∀ d, piH f (δ d).val = piH f d.val)
    (hr : ∀ (b : B) (v : V), b.val (r v) = r (b.val v))
    (hk : ∀ v u, δ (s.deltaK v u) = s.deltaK (r v) (r u)) :
    ∃ α : MulAut H, ∀ v (d : compD (piH f)), α (s.w v * d.val) = s.w (r v) * (δ d).val := by
  let e := s.coord.trans ((r.toEquiv.prodCongr δ.toEquiv).trans s.coord.symm)
  have eval (v : V) (d : compD (piH f)) : e (s.w v * d.val) = s.w (r v) * (δ d).val := by
    change s.coord.symm (r (s.coord (s.w v * d.val)).1, δ (s.coord (s.w v * d.val)).2) = _
    rw [s.coord_apply]
    rfl
  have mul (x y : H) : e (x*y) = e x * e y := by
    obtain ⟨⟨v,d⟩,rfl⟩ := s.enc_bij.2 x
    obtain ⟨⟨u,d'⟩,rfl⟩ := s.enc_bij.2 y
    change e (s.w v * d.val * (s.w u * d'.val)) =
      e (s.w v * d.val) * e (s.w u * d'.val)
    rw [s.collect,eval,eval,eval,s.collect,hδ,hr,map_add,map_mul,map_mul,map_pow,hk]
  exact ⟨{ toEquiv := e, map_mul' := mul },eval⟩

theorem impossible4 (δ : MulAut (compD (piH f)))
    (hδ : ∀ d, piH f (δ d).val = piH f d.val)
    (hc : δ (s.deltaK e1 e2) = s.deltaK e1 e2 ^ 4) : False := by
  have hk (v u : V) : δ (s.deltaK v u) = s.deltaK (doubleV v) (doubleV u) := by
    change δ (s.deltaK v u) = s.deltaK (v+v) (u+u)
    obtain ⟨n, hn⟩ := s.dk_pow v u
    rw [s.dk_double, hn, map_zpow, hc]
    group
  obtain ⟨α,hα⟩ := s.extend doubleV δ hδ (fun b v => map_add b.val v v) hk
  apply no_double (f α).b
  intro v
  have e := hα v 1
  simp only [OneMemClass.coe_one, map_one, mul_one] at e
  have ee := congrArg (piH f) e
  rw [pnatur,s.pw,s.pw,conj_tr,map_add] at ee
  exact two_inj (tr_inj ee)

theorem impossible1 (δ : MulAut (compD (piH f)))
    (hδ : ∀ d, piH f (δ d).val = piH f d.val)
    (hc : δ (s.deltaK e1 e2) = s.deltaK e1 e2)
    (hm : ∃ z : compD (piH f), piH f z.val = 1 ∧ δ z ≠ z) : False := by
  have hk (v u : V) : δ (s.deltaK v u) = s.deltaK v u := by
    obtain ⟨n,hn⟩ := s.dk_pow v u
    rw [hn,map_zpow,hc]
  obtain ⟨α,hα⟩ := s.extend (AddEquiv.refl V) δ hδ (fun _ _ => rfl) hk
  have hαp (x : H) : piH f (α x) = piH f x := by
    obtain ⟨⟨v,d⟩,rfl⟩ := s.enc_bij.2 x
    change piH f (α (s.w v * d.val)) = piH f (s.w v * d.val)
    rw [hα,map_mul,hδ,map_mul]
    rfl
  obtain ⟨a,ha,_⟩ := pfix_inner f (fun v => ⟨s.x v,s.px v⟩) α hαp
  obtain ⟨z,hz,hne⟩ := hm
  have he := hα 0 z
  simp only [map_zero,s.wzero,one_mul] at he
  apply hne
  apply Subtype.ext
  rw [← he,ha]
  change a * z.val * a⁻¹ = z.val
  rw [← (central_of_pi hz a).eq, mul_inv_cancel_right]

end ChoiceLift
end K629

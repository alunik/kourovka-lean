import K1715.Geometry

namespace K1715
open MvPolynomial

variable {n : ℕ} {f : Raw n}

def Witness (f : Raw n) (a b : Vec n) (g : Aut n) : Prop :=
  (∀ i, denote (a i) = g (X i)) ∧ (∀ i, denote (b i) = g⁻¹ (X i)) ∧
    g (denote f) = denote f

theorem agrees {a : Vec n} {g : Aut n} (h : ∀ i, denote (a i) = g (X i)) (x : Poly n) :
    subst a x = g x := by
  have e : subst a = g.toRingHom := hom_ext_int (fun i => (subst_var a i).trans (h i))
  exact DFunLike.congr_fun e x

theorem check_iff (f : Raw n) (a b : Vec n) :
    ((∀ i, subst a (denote (b i)) = X i) ∧ (∀ i, subst b (denote (a i)) = X i) ∧
    subst a (denote f) = denote f) ↔ ∃ g, Witness f a b g := by
  constructor
  · rintro ⟨hab, hba, hf⟩
    have e1 : (subst a).comp (subst b) = RingHom.id _ := by
      apply hom_ext_int
      intro i
      rw [RingHom.comp_apply, subst_var, hab, RingHom.id_apply]
    have e2 : (subst b).comp (subst a) = RingHom.id _ := by
      apply hom_ext_int
      intro i
      rw [RingHom.comp_apply, subst_var, hba, RingHom.id_apply]
    let g : Aut n := { subst a with
      invFun := subst b
      left_inv := fun x => DFunLike.congr_fun e2 x
      right_inv := fun x => DFunLike.congr_fun e1 x }
    exact ⟨g, fun i => (subst_var a i).symm, fun i => (subst_var b i).symm, hf⟩
  · rintro ⟨g, ha, hb, hf⟩
    exact ⟨fun i => by rw [agrees ha, hb, ← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply],
      fun i => by rw [agrees hb, ha, ← RingAut.mul_apply, inv_mul_cancel, RingAut.one_apply],
      (agrees ha _).trans hf⟩

structure Cert (f : Raw n) where
  a : Vec n
  b : Vec n
  ok : ∃ g, Witness f a b g

namespace Cert
noncomputable def val (x : Cert f) : Aut n := x.ok.choose
theorem spec (x : Cert f) : Witness f x.a x.b x.val := x.ok.choose_spec

theorem val_eq (x : Cert f) {g : Aut n} (h : ∀ i, denote (x.a i) = g (X i)) :
    x.val = g :=
  aut_ext fun i => (x.spec.1 i).symm.trans (h i)

def unit (f : Raw n) : Cert f :=
  ⟨vars n, vars n, 1, by simp [Witness]⟩

@[simp] theorem val_unit (f : Raw n) : (unit f).val = 1 :=
  val_eq _ (fun i => denote_vars i)

def flip (x : Cert f) : Cert f :=
  ⟨x.b, x.a, x.val⁻¹, x.spec.2.1, by rw [inv_inv]; exact x.spec.1,
    by rw [RingAut.inv_apply, RingEquiv.symm_apply_eq, x.spec.2.2]⟩

@[simp] theorem val_flip (x : Cert f) : x.flip.val = x.val⁻¹ :=
  val_eq _ x.spec.2.1

theorem eq_iff (x y : Cert f) : (∀ i, denote (x.a i) = denote (y.a i)) ↔ x.val = y.val := by
  refine ⟨fun h => x.val_eq fun i => (h i).trans (y.spec.1 i), ?_⟩
  intro e i
  rw [x.spec.1, y.spec.1, e]

end Cert
end K1715

import K629.Base

set_option autoImplicit false
noncomputable section
namespace K629

private theorem centerlessA (a : A) (hc : ∀ b : A, a * b = b * a) : a = 1 := by
  have hb : a.b = 1 := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro v
    have hv : tr (a.b.val v) = tr v := by
      rw [← conj_tr, hc, mul_inv_cancel_right]
    exact tr_inj hv
  have hv := congrArg A.v (hc (linA negB))
  simp at hv
  have h0 : a.v = 0 := by
    have ha := congrArg Prod.fst hv
    have hb' := congrArg Prod.snd hv
    change a.v.1 = -a.v.1 at ha
    change a.v.2 = -a.v.2 at hb'
    have h : ∀ z : F, z = -z → z = 0 := by decide
    exact Prod.ext (h _ ha) (h _ hb')
  exact A.ext h0 hb

private theorem abelianExponent {H : Type*} [CommGroup H] (f : MulAut H ≃* A) :
    ∀ x : H, x * x = 1 := by
  let ι : MulAut H :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => by rw [mul_inv_rev, mul_comm] }
  have hi : ι = 1 := by
    apply f.injective
    rw [map_one]
    apply centerlessA
    intro b
    obtain ⟨g, rfl⟩ := f.surjective b
    rw [← map_mul, ← map_mul]
    congr 1
    apply MulEquiv.ext
    intro x
    exact (map_inv g x).symm
  intro x
  have h : x⁻¹ = x := congrArg (fun k : MulAut H => k x) hi
  exact (congrArg (fun y => y * x) h.symm).trans (inv_mul_cancel x)

/-- An automorphism of order seven on a vector space over the two-element field
has a conjugate with which it does not commute. This works in infinite dimension. -/
private theorem transvectionObstruction {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (g : W ≃+ W) (v : W) (hv : g v ≠ v)
    (h7 : g (g (g (g (g (g (g v)))))) = v)
    (comm : ∀ t : W ≃+ W, g (t (g (t.symm v))) = t (g (t.symm (g v)))) : False := by
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (map_zero g)
  have hgz : g v ≠ 0 := by
    intro h
    exact hv0 (g.injective (h.trans (map_zero g).symm))
  have htwo : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hspan : g v ∉ Submodule.span (ZMod 2) ({v, g (g v)} : Set W) := by
    intro hg
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hg
    rcases htwo a with rfl | rfl <;> rcases htwo b with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hab
    · exact hgz hab.symm
    · exact hv (g.injective hab)
    · exact hv hab.symm
    · have h3 : g (g (g v)) = v := by
        have h := congrArg g hab
        rw [map_add] at h
        apply add_left_cancel (a := g v)
        rw [h]
        calc
          g (g v) = (v + g (g v)) + v := by
            rw [add_comm v, add_assoc, ZModModule.add_self, add_zero]
          _ = g v + v := congrArg (fun w => w + v) hab
      rw [h3, h3] at h7
      exact hv h7
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hspan
  have hφv : φ v = 0 := hker (Submodule.subset_span (by simp))
  have hφz : φ (g (g v)) = 0 := hker (Submodule.subset_span (by simp))
  have hφy : φ (g v) = 1 := (htwo _).resolve_left hφ
  let u : W → W := fun x => x + φ x • v
  have hu : Function.Involutive u := by
    intro x
    simp only [u, map_add, map_smul, hφv, smul_zero, add_zero, add_assoc,
      ZModModule.add_self]
  let t : W ≃+ W :=
    { toFun := u
      invFun := u
      left_inv := hu
      right_inv := hu
      map_add' := fun x y => by simp only [u, map_add, add_smul]; abel }
  have h := comm t
  change g (t (g (t v))) = t (g (t (g v))) at h
  have tv : t v = v := by change u v = v; simp [u, hφv]
  have ty : t (g v) = g v + v := by change u (g v) = _; simp [u, hφy]
  have tz : t (g (g v)) = g (g v) := by change u (g (g v)) = _; simp [u, hφz]
  rw [tv, ty, map_add, map_add, tz, ty] at h
  exact hv0 (add_left_cancel ((add_left_cancel h.symm).trans (add_zero _).symm))

universe u
theorem noncomm {H : Type u} [Group H] (f : MulAut H ≃* A) :
    ∃ x y : H, x * y ≠ y * x := by
  by_contra! hc
  let _ : CommGroup H := { ‹Group H› with mul_comm := hc }
  let _ : Module (ZMod 2) (Additive H) :=
    AddCommGroup.zmodModule (by
      intro x
      rw [two_nsmul]
      exact abelianExponent f x.toMul)
  let g := f.symm (tr e1)
  have fg : f g = tr e1 := f.apply_symm_apply _
  have hg : ∃ x : H, g x ≠ x := by
    by_contra! h
    have h1 : g = 1 := MulEquiv.ext h
    have h2 : e1 = 0 := congrArg A.v (fg.symm.trans ((congrArg f h1).trans (map_one f)))
    exact (by decide : e1 ≠ 0) h2
  obtain ⟨x, hx⟩ := hg
  have h7 : g ^ 7 = 1 := by
    apply f.injective
    rw [map_pow, fg, map_one]
    have hpow : ∀ n : ℕ, tr e1 ^ n = tr (n • e1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, succ_nsmul, tr_add]
    rw [hpow, show (7 : ℕ) • e1 = 0 by decide, tr_zero]
  have h7x := congrArg (fun k : MulAut H => k x) h7
  simp only [pow_succ, pow_zero, one_mul] at h7x
  apply transvectionObstruction g.toAdditive (Additive.ofMul x) hx h7x
  intro t
  let a : MulAut H := t.toMultiplicative
  have he : g * (a * g * a⁻¹) = (a * g * a⁻¹) * g := by
    apply f.injective
    simp only [map_mul, map_inv, fg, conj_tr, ← tr_add]
    rw [add_comm]
  exact congrArg (fun k : MulAut H => k x) he

end K629

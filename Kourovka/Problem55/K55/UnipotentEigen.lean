import K55.UnipotentPowers
import K55.UnipotentOrbit

/-!
On any nonzero representation over an algebraically closed field, find a joint
eigenvector for the center and powers of the two noncentral generators.
-/

namespace K55.Unipotent

open Module.End

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  (ρ : Γ →* (E ≃ₗ[K] E))

lemma eval_mul (g h : Γ) (v : E) : ρ (g*h) v = ρ g (ρ h v) := by
  rw [map_mul, LinearEquiv.mul_apply]

lemma eigen_ne_zero {g : Γ} {a : K} {v : E} (hv : v ≠ 0) (h : ρ g v = a • v) :
    a ≠ 0 := by
  rintro rfl
  apply hv
  apply (ρ g).injective
  rw [h, zero_smul, map_zero]

lemma eigen_pow {g : Γ} {a : K} {v : E} (h : ρ g v = a • v) (n : ℕ) :
    ρ (g^n) v = a^n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', eval_mul, ih, map_smul, h, smul_smul, pow_succ]

lemma eigen_zpow {g : Γ} {a : K} {v : E} (hv : v ≠ 0) (h : ρ g v = a • v) (n : ℤ) :
    ρ (g^n) v = a^n • v := by
  have ha := eigen_ne_zero ρ hv h
  have h' : ρ g⁻¹ v = a⁻¹ • v := by
    apply (ρ g).injective
    rw [← eval_mul, mul_inv_cancel, map_one, map_smul, h, inv_smul_smul₀ ha]
    rfl
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, eval_mul, h, map_smul, ih, smul_smul, zpow_add_one₀ ha, mul_comm a]
  | pred n ih =>
    rw [zpow_sub_one, eval_mul, h', map_smul, ih, smul_smul, zpow_sub_one₀ ha, mul_comm a⁻¹]

lemma transport {g h : Γ} {a : K} {v : E} (hc : Commute g h) (e : ρ g v = a • v) :
    ρ g (ρ h v) = a • (ρ h v) := by
  rw [← eval_mul, hc.eq, eval_mul, e, map_smul]

variable [FiniteDimensional K E]

lemma finite_eigen (g : Γ) : Set.Finite {a : K | ∃ v : E, v ≠ 0 ∧ ρ g v = a • v} := by
  apply (finite_hasEigenvalue (ρ g).toLinearMap).subset
  rintro a ⟨v, hv, he⟩
  exact hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.mpr he, hv⟩

lemma eigen_in [IsAlgClosed K] (g : Γ) (W : Submodule K E) (hne : W ≠ ⊥)
    (hW : ∀ v ∈ W, ρ g v ∈ W) :
    ∃ (a : K) (v : E), v ∈ W ∧ v ≠ 0 ∧ ρ g v = a • v := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  let f : Module.End K W := (ρ g).toLinearMap.restrict hW
  obtain ⟨a, ha⟩ := f.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  exact ⟨a, v.val, v.property, fun h => hv.2 (Subtype.ext h),
    congrArg Subtype.val hv.apply_eq_smul⟩

private def common (z : K) : Set K :=
  {a | ∃ v : E, v ≠ 0 ∧ ρ Γ.Z v = z • v ∧ ρ Γ.X v = a • v}

private lemma common_finite (z : K) : (common ρ z).Finite := by
  apply (finite_eigen ρ Γ.X).subset
  rintro _ ⟨v,hv,_,h⟩
  exact ⟨v,hv,h⟩

omit [FiniteDimensional K E] in
private lemma common_stable (z : K) : Set.MapsTo (z * ·) (common ρ z) (common ρ z) := by
  rintro a ⟨v,hv,hz,hx⟩
  have h1 : Γ.X * Γ.Y⁻¹ = Γ.Y⁻¹ * (Γ.Z * Γ.X) := by
    have h : Γ.Y * Γ.X = Γ.Z * Γ.X * Γ.Y := by simpa using Γ.Y_pow_X 1
    apply mul_left_cancel (a := Γ.Y)
    rw [← mul_assoc, h, mul_inv_cancel_right, mul_inv_cancel_left]
  refine ⟨ρ Γ.Y⁻¹ v, (map_ne_zero_iff _ (ρ Γ.Y⁻¹).injective).mpr hv,
    transport ρ Γ.Z_Y.inv_right hz, ?_⟩
  rw [← eval_mul, h1, eval_mul, eval_mul, hx, map_smul, hz, map_smul, map_smul, smul_smul,
    mul_comm a]

private lemma central_period {z a : K} (ha : a ∈ common ρ z) :
    ∃ r : ℕ, 0 < r ∧ z^r = 1 := by
  obtain ⟨v,hv,hz,hx⟩ := ha
  have hz0 := eigen_ne_zero ρ hv hz
  have ha0 := eigen_ne_zero ρ hv hx
  obtain ⟨r, hr, he⟩ := finite_period (common_finite ρ z) (common_stable ρ z)
    (fun _ _ _ _ e => mul_left_cancel₀ hz0 e) (x := a) ⟨v,hv,hz,hx⟩
  have hpow (n : ℕ) : (z * ·)^[n] a = z^n * a := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
  rw [hpow] at he
  exact ⟨r, hr, mul_right_cancel₀ ha0 (he.trans (one_mul a).symm)⟩

lemma joint_eigen [IsAlgClosed K] [Nontrivial E] :
    ∃ (r : ℕ) (z a b : K) (v : E), 0 < r ∧ z^r = 1 ∧ v ≠ 0 ∧
      ρ Γ.Z v = z • v ∧ ρ (Γ.X^r) v = a • v ∧ ρ (Γ.Y^r) v = b • v := by
  obtain ⟨z,hz⟩ := exists_eigenvalue (ρ Γ.Z).toLinearMap
  let W := eigenspace (ρ Γ.Z).toLinearMap z
  obtain ⟨a,v,hv,hv0,hx⟩ := eigen_in ρ Γ.X W hz fun u hu =>
    mem_eigenspace_iff.mpr (transport ρ Γ.Z_X (mem_eigenspace_iff.mp hu))
  have hvz : ρ Γ.Z v = z • v := mem_eigenspace_iff.mp hv
  obtain ⟨r,hr,he⟩ := central_period ρ (z := z) (a := a) ⟨v,hv0,hvz,hx⟩
  let U := W ⊓ eigenspace (ρ Γ.X).toLinearMap a
  have hu : U ≠ ⊥ := by
    have hmem : v ∈ U := ⟨hv, mem_eigenspace_iff.mpr hx⟩
    intro heq
    rw [heq, Submodule.mem_bot] at hmem
    exact hv0 hmem
  have hU (w : E) (hw : w ∈ U) : ρ (Γ.Y^r) w ∈ U := by
    have hwz : ρ Γ.Z w = z • w := mem_eigenspace_iff.mp hw.1
    have hwx : ρ Γ.X w = a • w := mem_eigenspace_iff.mp hw.2
    refine ⟨mem_eigenspace_iff.mpr (transport ρ (Γ.Z_Y.pow_right r) hwz),
      mem_eigenspace_iff.mpr ?_⟩
    have e : Γ.Y^r * Γ.X = Γ.X * (Γ.Y^r) * Γ.Z^r := by
      rw [Γ.Y_pow_X, (Γ.Z_X.pow_left r).eq, mul_assoc, (Γ.Z_Y.pow_pow r r).eq, mul_assoc]
    have h1 := congrArg (fun g => ρ g w) e
    change ρ (Γ.Y^r * Γ.X) w = ρ (Γ.X * Γ.Y^r * Γ.Z^r) w at h1
    rw [eval_mul, hwx, map_smul, eval_mul, eigen_pow ρ hwz, he, one_smul, eval_mul] at h1
    exact h1.symm
  obtain ⟨b,w,hw,hw0,hy⟩ := eigen_in ρ (Γ.Y^r) U hu hU
  exact ⟨r,z,a^r,b,w,hr,he,hw0,mem_eigenspace_iff.mp hw.1,
    eigen_pow ρ (mem_eigenspace_iff.mp hw.2) r,hy⟩

end K55.Unipotent

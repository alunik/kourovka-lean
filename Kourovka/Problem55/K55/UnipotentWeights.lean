import K55.UnipotentEigen

/-!
After raising each scalar to the central period, conjugation gives the monomial
transformation exactly. Its periodicity supplies a simultaneous fixed vector.
-/

namespace K55.Unipotent

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  (ρ : Γ →* (E ≃ₗ[K] E))

private def weights (r : ℕ) (z : K) : Set (K × K) :=
  {p | ∃ (a b : K) (v : E), v ≠ 0 ∧ ρ Γ.Z v = z • v ∧
     ρ (Γ.X^r) v = a • v ∧ ρ (Γ.Y^r) v = b • v ∧ p = (a^r,b^r)}

private lemma weights_finite [FiniteDimensional K E] (r : ℕ) (z : K) :
    (weights ρ r z).Finite := by
  have h := (finite_eigen ρ (Γ.X^r)).prod (finite_eigen ρ (Γ.Y^r))
  apply (h.image fun p : K × K => (p.1^r,p.2^r)).subset
  rintro _ ⟨a,b,v,hv,_,hx,hy,rfl⟩
  exact ⟨(a,b), ⟨⟨v,hv,hx⟩, ⟨v,hv,hy⟩⟩, rfl⟩

private lemma weights_nonzero (r : ℕ) (z : K) (p : K × K) (h : p ∈ weights ρ r z) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  obtain ⟨a,b,v,hv,_,hx,hy,rfl⟩ := h
  exact ⟨pow_ne_zero _ (eigen_ne_zero ρ hv hx), pow_ne_zero _ (eigen_ne_zero ρ hv hy)⟩

private lemma weights_stable {r : ℕ} {z : K} (he : z^r = 1) :
    Set.MapsTo monomial (weights ρ r z) (weights ρ r z) := by
  rintro _ ⟨a,b,v,hv,hz,hx,hy,rfl⟩
  obtain ⟨c, hc⟩ := Γ.X_pow_T_inv r
  obtain ⟨d, hd⟩ := Γ.Y_pow_T_inv r
  refine ⟨z^c * (b * a^2), z^d * (b*a), ρ Γ.T⁻¹ v,
    (map_ne_zero_iff _ (ρ Γ.T⁻¹).injective).mpr hv, transport ρ Γ.Z_T_inv hz, ?_, ?_, ?_⟩
  · rw [← eval_mul, hc]
    simp only [eval_mul, eigen_zpow ρ hv hz c, hy, eigen_pow ρ hx 2, map_smul, smul_smul]
  · rw [← eval_mul, hd]
    simp only [eval_mul, eigen_zpow ρ hv hz d, hy, hx, map_smul, smul_smul]
  · have hk (k : ℤ) : (z^k)^r = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
    simp only [monomial, mul_pow, hk, one_mul]
    rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
    exact Prod.ext (mul_comm ..) (mul_comm ..)

private lemma fixed_zpow {g : Γ} {v : E} (hv : v ≠ 0) (h : ρ g v = v) (k : ℤ) :
    ρ (g^k) v = v := by
  have e : ρ g v = (1:K) • v := by rw [one_smul, h]
  rw [eigen_zpow ρ hv e, one_zpow, one_smul]

lemma fixed_all {v : E} (hv : v ≠ 0) (r : ℕ)
    (hx : ρ (Γ.X^r) v = v) (hy : ρ (Γ.Y^r) v = v) (hz : ρ (Γ.Z^r) v = v) (h : H) :
    ρ (Γ.ι (h^(2*r))) v = v := by
  rw [H.even_power]
  simp only [map_mul Γ.ι, map_zpow Γ.ι, map_pow Γ.ι]
  rw [← Γ.X, ← Γ.Y, ← Γ.Z]
  rw [eval_mul, fixed_zpow ρ hv hz, eval_mul, fixed_zpow ρ hv hy, fixed_zpow ρ hv hx]

theorem exists_power_fixed [FiniteDimensional K E] [IsAlgClosed K] [Nontrivial E] :
    ∃ (m : ℕ) (v : E), 0 < m ∧ v ≠ 0 ∧ ∀ h : H, ρ (Γ.ι (h^m)) v = v := by
  obtain ⟨r,z,a,b,v,hr,he,hv,hz,hx,hy⟩ := joint_eigen ρ
  have hp : (a^r,b^r) ∈ weights ρ r z := ⟨a,b,v,hv,hz,hx,hy,rfl⟩
  obtain ⟨n,hn,hper⟩ := finite_period (weights_finite ρ r z) (weights_stable ρ he)
    (monomial_injOn (weights_nonzero ρ r z)) hp
  obtain ⟨ha,hb⟩ := weights_nonzero ρ r z _ hp
  obtain ⟨k,hk,h1,h2⟩ := monomial_torsion ha hb hn hper
  change (a^r)^k = 1 at h1
  change (b^r)^k = 1 at h2
  refine ⟨2*(r*(r*k)), v, by positivity, hv, fixed_all ρ hv (r*(r*k)) ?_ ?_ ?_⟩
  · rw [pow_mul, eigen_pow ρ hx, pow_mul, h1, one_smul]
  · rw [pow_mul, eigen_pow ρ hy, pow_mul, h2, one_smul]
  · rw [eigen_pow ρ hz, pow_mul, he, one_pow, one_smul]

end K55.Unipotent

import K55.LaurentLeading

/-! A Laurent complement for the fixed units. -/

noncomputable section
namespace K55.Laurent

variable {A K ι : Type} [CommGroup A] [Field K]
  {σ : ι → MulAut A} {τ : ι → RingAut K} {j : A →* Kˣ}
  {V W : Subgroup A} {t : A}

/-- A rational function of the current variables cannot have the same
multipliers as a new monomial. -/
def Closed (σ : ι → MulAut A) (τ : ι → RingAut K) (j : A →* Kˣ) (V : Subgroup A) :=
  ∀ u : A, (∀ i, σ i u / u ∈ V) →
    ∀ b ∈ field j (constants τ) V, b ≠ 0 →
      (∀ i, τ i b = b * (j (σ i u / u) : K)) → u ∈ V

variable (he : ∀ i a, τ i (j a) = (j (σ i a) : K)) (hj : Function.Injective j)

include he in
theorem base_fixed (u : A) (hu : u ∈ fixed σ) : (j u : K) ∈ constants τ := by
  intro i
  rw [he, mem_fixed.mp hu i]

include he hj in
theorem closed_fixed : Closed σ τ j (fixed σ) := by
  intro u _ b hb hb₀ h
  rw [base_field (base_fixed he)] at hb
  intro i
  apply hj
  have heq := h i
  rw [mem_constants.mp hb i] at heq
  have hw : j (σ i u / u) = 1 := Units.ext (mul_left_cancel₀ hb₀
    (heq.symm.trans (mul_one b).symm))
  rw [map_div, div_eq_one] at hw
  exact hw

include he in
theorem step_transcendental (hv : Flag σ V) (hV : Closed σ τ j V)
    (ht : t ∉ V) (hs : V.PowSaturated) (hd : ∀ i, σ i t / t ∈ V) :
    Transcendental (field j (constants τ) V) (j t : K) := by
  intro halg
  obtain ⟨n,hn,b,hb,hb0,h⟩ := integral_cocycle halg.isIntegral (j t).ne_zero
  have hp : t ^ n ∈ V := by
    apply hV (t ^ n) _ b hb hb0
    · intro i
      have h₁ : τ i (j t) = (j (σ i t / t) : K) * (j t : K) := by
        rw [he,map_div,Units.val_div_eq_div_val,div_mul_cancel₀ _ (j t).ne_zero]
      rw [map_pow, ← div_pow, map_pow, Units.val_pow_eq_pow_val]
      exact h (τ i) (field_stable he hv i) _ (field_mono (hd i)) (j _).ne_zero h₁
    · intro i
      rw [map_pow, ← div_pow]
      exact V.pow_mem (hd i) n
  exact ht ((hs hp).resolve_left hn.ne')

private theorem move_multiplier {b a w z : K} (ha : a ≠ 0) {r s : ℕ}
    (h : z * a ^ r = b * w * a ^ s) :
    z = b * (w * a ^ s / a ^ r) := by
  rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ ha), ← mul_assoc]
  exact h

include he in
theorem closed_step (hv : Flag σ V) (hV : Closed σ τ j V)
    (ht : t ∉ V) (hs : V.PowSaturated) (hd : ∀ i, σ i t / t ∈ V)
    (hw : ∀ a, a ∈ W ↔ ∃ n : ℤ, a / t ^ n ∈ V) : Closed σ τ j W := by
  intro u hu x hx hx0 hxσ
  rw [field_step j (constants τ) hw] at hx
  obtain ⟨r,s,b,hb,hb0,h⟩ := rational_cocycle
    (step_transcendental he hv hV ht hs hd) (j t).ne_zero hx hx0
  have hh (i : ι) : σ i u / u ∈ V ∧
      τ i b * (j (σ i t / t) : K) ^ r =
        b * (j (σ i u / u) : K) * (j (σ i t / t) : K) ^ s := by
    obtain ⟨k,hk⟩ := (hw _).mp (hu i)
    have h₁ : τ i (j t) = (j (σ i t / t) : K) * (j t : K) := by
      rw [he,map_div,Units.val_div_eq_div_val,div_mul_cancel₀ _ (j t).ne_zero]
    have h₂ : τ i x = x * (j (σ i u / u / t ^ k) : K) * (j t : K) ^ k := by
      rw [hxσ, map_div _ (σ i u / u) (t ^ k), map_zpow, Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val, mul_assoc, div_mul_cancel₀ _ (zpow_ne_zero k (j t).ne_zero)]
    obtain ⟨rfl,hb'⟩ := h (τ i) (field_stable he hv i) _ (field_mono (hd i))
      (j _).ne_zero h₁ _ (field_mono hk) (j _).ne_zero k h₂
    simpa only [zpow_zero,div_one] using And.intro hk hb'
  have heq (i : ι) :
      σ i (u * t ^ s / t ^ r) / (u * t ^ s / t ^ r) =
        (σ i u / u) * (σ i t / t) ^ s / (σ i t / t) ^ r := by
    rw [map_div,map_mul,map_pow,map_pow,div_div_div_comm,mul_div_mul_comm,div_pow,div_pow]
  have hv' : u * t ^ s / t ^ r ∈ V := by
    apply hV _ _ b hb hb0
    · intro i
      rw [heq,map_div,map_mul,map_pow,map_pow,Units.val_div_eq_div_val,Units.val_mul,
        Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
      exact move_multiplier (j _).ne_zero (hh i).2
    · intro i
      rw [heq]
      exact V.div_mem (V.mul_mem (hh i).1 (V.pow_mem (hd i) _)) (V.pow_mem (hd i) _)
  refine (hw u).mpr ⟨(r : ℤ) - s, ?_⟩
  rw [zpow_sub,zpow_natCast,zpow_natCast,← div_eq_mul_inv,div_div_eq_mul_div]
  exact hv'

include he hj in
theorem Flag.closed (hv : Flag σ V) : Closed σ τ j V := by
  induction hv with
  | base => exact closed_fixed he hj
  | step hv _ ht hs hd hw ih => exact closed_step he hv ih ht hs hd hw

include he hj in
theorem Flag.transcendental (hv : Flag σ V)
    (ht : t ∉ V) (hs : V.PowSaturated) (hd : ∀ i, σ i t / t ∈ V) :
    Transcendental (field j (constants τ) V) (j t : K) :=
  step_transcendental he hv (hv.closed he hj) ht hs hd

include he hj in
theorem Flag.tower (hv : Flag σ V) :
    Tower τ (field j (constants τ) V) (coeff j (constants τ) V) := by
  induction hv with
  | base =>
    rw [base_field (base_fixed he),base_coeff (base_fixed he)]
    exact .base _ (fun i _ hx => mem_constants.mp hx i)
  | @step V W hv t ht hs hd hw ih =>
    rw [field_step j _ hw,coeff_step j _ hw]
    refine .step ih _ (hv.transcendental he hj ht hs hd) ?_
    intro i
    refine ⟨_,coeff_mono (hd i),?_,?_⟩
    · simpa only [map_inv,Units.val_inv_eq_inv_val] using
        coeff_mono (j := j) (L := constants τ) (V.inv_mem (hd i))
    · rw [he,map_div,Units.val_div_eq_div_val,div_mul_cancel₀ _ (j t).ne_zero]

end K55.Laurent

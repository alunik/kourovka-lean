import K49.Tools

/-!
The kernel action on the nilpotent subgroup is inner.  Conjugation by an
element above -I gives twice the putative conjugating vector.  Applying the
two elementary shears forces each of its integral coordinates to be even.
-/

noncomputable section
namespace K49.Data

private def shMinus : L where
  toFun v := -v
  invFun v := -v
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' v w := by simp [add_comm]

private def shUpper : L where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 - v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring

private def shLower : L where
  toFun v := (v.1, v.1 + v.2)
  invFun v := (v.1, v.2 - v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' v w := by ext <;> simp; ring

private theorem shMinus_rho (z : E) : rho shMinus false z = z := by
  ext <;> norm_num [rho, shMinus, det, D, p, q]

variable {G : Type} [Group G] {k : ℕ} (d : Data G k) (a : MulAut G)
  (hn : ∀ x, d.N x → d.N (a x) ∧ d.v (a x) = d.v x)
  (hc : ∀ x, d.C x → a x = x)
  (hb : ∀ g, d.N (a g * g⁻¹))

include hn in
private theorem sh_c {x : G} (hx : d.N x) : d.C (a x * x⁻¹) := by
  obtain ⟨ha, hv⟩ := hn x hx
  refine (d.c_iff _).mpr ⟨d.n_mul ha (d.n_inv hx), ?_⟩
  rw [d.v_mul ha (d.n_inv hx), hv, d.v_inv hx, add_neg_cancel]

include hn hb in
private theorem sh_compare (g : G) {x : G} (hx : d.N x) :
    d.z (a (g*x*g⁻¹) * (g*x*g⁻¹)⁻¹) =
      rho (d.lin g) (d.neg g) (d.z (a x*x⁻¹)) +
      ((k : ℚ) * (D (d.v (a g*g⁻¹)) (d.lin g (d.v x)) : ℚ)) • e := by
  have hx' := sh_c d a hn hx
  have hlin : d.lin (a g) = d.lin g := by
    have h := ((d.n_iff _).mp (hb g)).1
    have ht := d.lin_mul (a g*g⁻¹) g
    rw [h] at ht
    simpa using ht
  have hneg : d.neg (a g) = d.neg g := by
    have h := ((d.n_iff _).mp (hb g)).2
    have ht := d.neg_mul (a g*g⁻¹) g
    rw [h] at ht
    simpa using ht
  have he : a (g*x*g⁻¹) * (g*x*g⁻¹)⁻¹ =
      (a g * (a x*x⁻¹) * (a g)⁻¹) *
      ((a g*g⁻¹)*(g*x*g⁻¹)*(a g*g⁻¹)⁻¹*(g*x*g⁻¹)⁻¹) := by
    rw [map_mul, map_mul, map_inv]
    group
  rw [he, d.z_mul (d.c_conj (a g) hx') (d.c_comm (hb g) (d.n_conj g hx)),
    d.z_conj (a g) hx', d.comm (hb g) (d.n_conj g hx), d.v_conj g hx, hlin, hneg]

include hn hc hb in
private theorem sh_double (g : G) (hg : d.lin g = shMinus) (hs : d.neg g = false)
    {x : G} (hx : d.N x) :
    d.z (a x*x⁻¹) + d.z (a x*x⁻¹) =
      ((k : ℚ) * (D (d.v (a g*g⁻¹)) (d.v x) : ℚ)) • e := by
  have hu := d.n_conj g hx
  have huv : d.v (g*x*g⁻¹) = -d.v x := by rw [d.v_conj g hx, hg]; rfl
  have hfix := hc ((g*x*g⁻¹)*x) ((d.c_iff _).mpr
    ⟨d.n_mul hu hx, by rw [d.v_mul hu hx, huv, neg_add_cancel]⟩)
  rw [map_mul] at hfix
  have he : a (g*x*g⁻¹) * (g*x*g⁻¹)⁻¹ =
      (g*x*g⁻¹) * (a x*x⁻¹)⁻¹ * (g*x*g⁻¹)⁻¹ := by
    rw [mul_inv_rev (a x) x⁻¹, inv_inv, ← mul_assoc (g*x*g⁻¹) x, ← hfix]
    group
  have hcmp := sh_compare d a hn hb g hx
  obtain ⟨hl, hr⟩ := (d.n_iff _).mp hu
  have hx' := sh_c d a hn hx
  have hD : D (d.v (a g*g⁻¹)) (shMinus (d.v x)) = -D (d.v (a g*g⁻¹)) (d.v x) := by
    change D (d.v (a g*g⁻¹)) (-d.v x) = _
    simp [D]
    ring
  rw [he, d.z_conj _ (d.c_inv hx'), hl, hr, rho_one, d.z_inv hx',
    hg, hs, shMinus_rho, hD, Int.cast_neg, mul_neg, neg_smul] at hcmp
  calc
    d.z (a x*x⁻¹) + d.z (a x*x⁻¹) = d.z (a x*x⁻¹) - -d.z (a x*x⁻¹) := by abel
    _ = _ := by rw [hcmp]; abel

include hn hb in
private theorem sh_even (b : V) (hh : ∀ x, d.N x →
    d.z (a x*x⁻¹) + d.z (a x*x⁻¹) = ((k : ℚ) * (D b (d.v x) : ℚ)) • e)
    (A : L) (ha : det A = 1) (v : V) :
    ∃ c : ℤ, D b (A v) - D b v = c + c := by
  obtain ⟨x, hx, hv⟩ := d.v_onto v
  obtain ⟨g, hg, hs⟩ := d.onto A
  let c := D (d.v (a g*g⁻¹)) (A v)
  refine ⟨c, ?_⟩
  have h₁ := congrArg Prod.fst (hh x hx)
  have h₂ := congrArg Prod.fst (hh _ (d.n_conj g hx))
  have h₃ := congrArg Prod.fst (sh_compare d a hn hb g hx)
  simp [e, hv] at h₁
  simp [e, d.v_conj g hx, hg, hv] at h₂
  simp [rho, e, hg, ha, hv, hs] at h₃
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
  have h : ((D b (A v) : ℚ) - (D b v : ℚ)) = (c : ℚ) + (c : ℚ) := by
    apply mul_left_cancel₀ hk
    dsimp [c]
    linarith only [h₁, h₂, h₃]
  exact_mod_cast h

private theorem sh_cancel {s t : E} (h : s+s = t+t) : s = t := by
  calc
    s = (1/2 : ℚ) • (s+s) := by rw [← two_smul ℚ, smul_smul]; norm_num
    _ = (1/2 : ℚ) • (t+t) := by rw [h]
    _ = t := by rw [← two_smul ℚ, smul_smul]; norm_num

include hn hc hb in
theorem shear : ∃ y, d.N y ∧ ∀ x, d.N x → a x = y*x*y⁻¹ := by
  obtain ⟨g, hg, hs⟩ := d.onto shMinus
  let b := d.v (a g*g⁻¹)
  have hh : ∀ x, d.N x →
      d.z (a x*x⁻¹) + d.z (a x*x⁻¹) = ((k : ℚ) * (D b (d.v x) : ℚ)) • e :=
    fun _ hx => sh_double d a hn hc hb g hg hs hx
  obtain ⟨s, hs'⟩ := sh_even d a hn hb b hh shLower (by norm_num [det, shLower, D, p, q]) p
  obtain ⟨t, ht'⟩ := sh_even d a hn hb b hh shUpper (by norm_num [det, shUpper, D, p, q]) q
  simp [D, shLower, p] at hs'
  simp [D, shUpper, q] at ht'
  have h₁ : b.1 = s+s := by omega
  have h₂ : b.2 = -t + -t := by omega
  obtain ⟨y, hy, hv⟩ := d.v_onto (s,-t)
  refine ⟨y, hy, fun x hx => ?_⟩
  suffices h : a x * x⁻¹ = y*x*y⁻¹*x⁻¹ from mul_right_cancel h
  apply d.z_inj (sh_c d a hn hx) (d.c_comm hy hx)
  apply sh_cancel
  have hD : D b (d.v x) = D (s,-t) (d.v x) + D (s,-t) (d.v x) := by
    simp only [D, h₁, h₂]
    ring
  rw [hh x hx, d.comm hy hx, hv, hD, Int.cast_add, mul_add, add_smul]

end K49.Data

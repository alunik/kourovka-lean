import K49.Basic
noncomputable section
namespace K49

theorem lin_formula (A : L) (v : V) : A v = v.1 • A p + v.2 • A q := by
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  congr 1
  ext <;> simp [p, q]

theorem D_lin (A : L) (v w : V) : D (A v) (A w) = det A * D v w := by
  rw [lin_formula A v, lin_formula A w]
  simp [D, det]
  ring

theorem det_mul (A B : L) : det (A*B) = det A * det B :=
  D_lin A (B p) (B q)

@[simp] theorem det_one : det 1 = 1 := by norm_num [det, D, p, q]
theorem det_pm (A : L) : det A = 1 ∨ det A = -1 := by
  have h : det A * det A⁻¹ = 1 := by rw [← det_mul, mul_inv_cancel, det_one]
  exact Int.isUnit_iff.mp ⟨⟨det A,det A⁻¹,h,by rw [mul_comm]; exact h⟩,rfl⟩

@[simp] theorem rho_one (x : E) : rho 1 false x = x := by
  ext <;> simp [rho, p, q]
theorem rho_add (A : L) (b : Bool) (x y : E) : rho A b (x+y) = rho A b x + rho A b y := by
  cases b <;> ext <;> simp [rho] <;> ring
theorem rho_sub (A : L) (b : Bool) (x y : E) : rho A b (x-y) = rho A b x - rho A b y := by
  cases b <;> ext <;> simp [rho] <;> ring
theorem rho_smul (A : L) (b : Bool) (t : ℚ) (x : E) : rho A b (t • x) = t • rho A b x := by
  cases b <;> ext <;> simp [rho] <;> ring
theorem rho_nsmul (A : L) (b : Bool) (n : ℕ) (x : E) : rho A b (n • x) = n • rho A b x := by
  simpa only [Nat.cast_smul_eq_nsmul] using rho_smul A b (n : ℚ) x
theorem rho_axis (A : L) (b : Bool) (t : ℚ) : rho A b (t • e) = ((det A : ℚ)*t) • e := by
  ext <;> simp [rho, e]

namespace Data
variable {G : Type} [Group G] {k : ℕ} (d : Data G k) {x y : G}
@[simp] theorem lin_one : d.lin 1 = 1 := by
  have h := d.lin_mul 1 1
  rw [one_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm
@[simp] theorem neg_one : d.neg 1 = false := by
  have h := d.neg_mul 1 1
  rw [one_mul] at h
  simpa using h
@[simp] theorem lin_inv (x : G) : d.lin x⁻¹ = (d.lin x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← d.lin_mul, mul_inv_cancel, d.lin_one]
@[simp] theorem neg_inv (x : G) : d.neg x⁻¹ = d.neg x := by
  have h := d.neg_mul x x⁻¹
  rw [mul_inv_cancel, d.neg_one] at h
  cases h₁ : d.neg x <;> cases h₂ : d.neg x⁻¹ <;> simp_all
theorem n_one : d.N 1 := (d.n_iff _).mpr ⟨d.lin_one,d.neg_one⟩
theorem n_mul (hx : d.N x) (hy : d.N y) : d.N (x*y) := by
  obtain ⟨a,b⟩ := (d.n_iff _).mp hx
  obtain ⟨c,f⟩ := (d.n_iff _).mp hy
  simp [d.n_iff, d.lin_mul, d.neg_mul, a,b,c,f]
theorem n_inv (hx : d.N x) : d.N x⁻¹ := by
  obtain ⟨a,b⟩ := (d.n_iff _).mp hx
  simp [d.n_iff, a,b]
theorem n_conj (g : G) (hx : d.N x) : d.N (g*x*g⁻¹) := by
  obtain ⟨a,b⟩ := (d.n_iff _).mp hx
  simp [d.n_iff, d.lin_mul, d.neg_mul, a,b]
@[simp] theorem v_one : d.v 1 = 0 := by
  have h := d.v_mul d.n_one d.n_one
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm
theorem v_inv (hx : d.N x) : d.v x⁻¹ = -d.v x := by
  have h := d.v_mul hx (d.n_inv hx)
  rw [mul_inv_cancel,d.v_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem cn (hx : d.C x) : d.N x := ((d.c_iff _).mp hx).1
theorem cv (hx : d.C x) : d.v x = 0 := ((d.c_iff _).mp hx).2
theorem c_one : d.C 1 := (d.c_iff _).mpr ⟨d.n_one,d.v_one⟩
theorem c_mul (hx : d.C x) (hy : d.C y) : d.C (x*y) := by
  exact (d.c_iff _).mpr ⟨d.n_mul (d.cn hx) (d.cn hy), by rw [d.v_mul (d.cn hx) (d.cn hy), d.cv hx, d.cv hy, zero_add]⟩
theorem c_inv (hx : d.C x) : d.C x⁻¹ := by
  exact (d.c_iff _).mpr ⟨d.n_inv (d.cn hx), by rw [d.v_inv (d.cn hx), d.cv hx, neg_zero]⟩
theorem c_conj (g : G) (hx : d.C x) : d.C (g*x*g⁻¹) := by
  exact (d.c_iff _).mpr ⟨d.n_conj g (d.cn hx), by rw [d.v_conj g (d.cn hx), d.cv hx, map_zero]⟩
@[simp] theorem z_one : d.z 1 = 0 := by
  have h := d.z_mul d.c_one d.c_one
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm
theorem z_inv (hx : d.C x) : d.z x⁻¹ = -d.z x := by
  have h := d.z_mul hx (d.c_inv hx)
  rw [mul_inv_cancel,d.z_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem c_comm (hx : d.N x) (hy : d.N y) : d.C (x*y*x⁻¹*y⁻¹) := by
  refine (d.c_iff _).mpr ⟨d.n_mul (d.n_conj x hy) (d.n_inv hy), ?_⟩
  rw [d.v_mul (d.n_conj x hy) (d.n_inv hy), d.v_conj x hy, d.v_inv hy, ((d.n_iff _).mp hx).1]
  exact add_neg_cancel _
theorem central (hx : d.N x) (hy : d.C y) : x*y = y*x := by
  obtain ⟨a,b⟩ := (d.n_iff _).mp hx
  have h : x*y*x⁻¹ = y := d.z_inj (d.c_conj x hy) hy (by rw [d.z_conj x hy, a,b,rho_one])
  exact mul_inv_eq_iff_eq_mul.mp h
end Data
end K49


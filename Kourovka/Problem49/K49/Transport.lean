import K49.Representation
noncomputable section
namespace K49

variable {G : Type} [Group G] {k : ℕ} {d : Data G k}

structure Transport {G : Type} [Group G] {k : ℕ} (d : Data G k) where
  lin : MulAut G → L
  neg : MulAut G → Bool
  mapN : ∀ (a : MulAut G) {x : G}, d.N x → d.N (a x)
  mapC : ∀ (a : MulAut G) {x : G}, d.C x → d.C (a x)
  plane : ∀ (a : MulAut G) (x : G), d.N x → d.v (a x) = lin a (d.v x)
  space : ∀ (a : MulAut G) (x : G), d.C x → d.z (a x) = rho (lin a) (neg a) (d.z x)

namespace Transport
variable (t : Transport d)
theorem lin_mul (a b : MulAut G) : t.lin (a*b) = t.lin a * t.lin b := by
  ext u : 1
  obtain ⟨x,hx,rfl⟩ := d.v_onto u
  rw [← t.plane (a*b) x hx]
  change d.v (a (b x)) = t.lin a (t.lin b (d.v x))
  rw [t.plane a _ (t.mapN b hx),t.plane b x hx]

theorem neg_mul (a b : MulAut G) : t.neg (a*b) = xor (t.neg a) (t.neg b) := by
  apply d.compare_sign (t.lin (a*b))
  intro x hx
  rw [← t.space _ x hx,t.lin_mul,rho_mul]
  change d.z (a (b x)) = _
  rw [t.space a _ (t.mapC b hx), t.space b x hx]

theorem lin_inner (g : G) : t.lin (MulAut.conj g) = d.lin g := by
  ext u : 1
  obtain ⟨x,hx,rfl⟩ := d.v_onto u
  rw [← t.plane _ x hx]
  exact d.v_conj g hx

theorem neg_inner (g : G) : t.neg (MulAut.conj g) = d.neg g := by
  apply d.compare_sign (d.lin g)
  intro x hx
  have h := t.space (MulAut.conj g) x hx
  rw [t.lin_inner] at h
  exact h.symm.trans (d.z_conj g hx)

theorem onto (A : L) : ∃ a, t.lin a = A ∧ t.neg a = false := by
  obtain ⟨g,hg,hf⟩ := d.onto A
  exact ⟨MulAut.conj g,(t.lin_inner g).trans hg,(t.neg_inner g).trans hf⟩

def N (a : MulAut G) := t.lin a = 1 ∧ t.neg a = false
theorem n_iff (a : MulAut G) : t.N a ↔
    (∀ x, d.N x → d.v (a x) = d.v x) ∧ (∀ x, d.C x → a x = x) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun x hx => ?_, fun x hx => d.z_inj (t.mapC a hx) hx ?_⟩
    · rw [t.plane a x hx,h₁]; rfl
    · rw [t.space a x hx, h₁,h₂,rho_one]
  · rintro ⟨h₁,h₂⟩
    have ha : t.lin a = 1 := by
      ext u : 1
      obtain ⟨x,hx,rfl⟩ := d.v_onto u
      exact (t.plane a x hx).symm.trans (h₁ x hx)
    refine ⟨ha,d.compare_sign 1 ?_⟩
    intro x hx
    have h := t.space a x hx
    rw [h₂ x hx,ha] at h
    exact h.symm.trans (rho_one _).symm

theorem diff {a : MulAut G} (ha : t.N a) (g : G) : d.N (a g * g⁻¹) := by
  have hc : MulAut.conj (a g * g⁻¹) = a * MulAut.conj g * a⁻¹ * (MulAut.conj g)⁻¹ := by
    rw [map_mul, map_inv]
    congr 1
    ext x
    simp [MulAut.conj_apply]
  rw [d.n_iff, ← t.lin_inner, ← t.neg_inner, hc]
  have h1 : t.lin 1 = 1 := by simpa using t.lin_inner (1:G)
  have h2 : t.neg 1 = false := by simpa using t.neg_inner (1:G)
  have li (b : MulAut G) : t.lin b⁻¹ = (t.lin b)⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [← t.lin_mul,mul_inv_cancel,h1]
  have ni (b : MulAut G) : t.neg b⁻¹ = t.neg b := by
    have h := t.neg_mul b b⁻¹
    rw [mul_inv_cancel,h2] at h
    cases h₁ : t.neg b <;> cases h₂ : t.neg b⁻¹ <;> simp [h₁,h₂] at h ⊢
  simp [t.lin_mul,t.neg_mul,li,ni,ha.1,ha.2]

end Transport

def FixedN (d : Data G k) (a : MulAut G) := ∀ x, d.N x → a x = x
theorem Transport.fixedN_mem (t : Transport d) {a : MulAut G} (ha : FixedN d a) : t.N a :=
  (t.n_iff _).mpr ⟨fun x hx => congrArg d.v (ha _ hx), fun x hx => ha x (d.cn hx)⟩

theorem Transport.fixedN_diff (t : Transport d) {a : MulAut G} (ha : FixedN d a) (g : G) :
    d.C (a g * g⁻¹) := by
  apply d.c_of_commutes (t.diff (t.fixedN_mem ha) g)
  intro x hx
  have h := ha _ (d.n_conj g (d.n_conj g⁻¹ hx))
  -- Apply the automorphism to g*(g⁻¹*x*g)*g⁻¹, fixing the inner conjugate.
  have h'' : a g * (g⁻¹ * x * (g⁻¹)⁻¹) * (a g)⁻¹ = g * (g⁻¹ * x * (g⁻¹)⁻¹) * g⁻¹ := by
    rw [map_mul, map_mul, map_inv, ha _ (d.n_conj g⁻¹ hx)] at h
    exact h
  calc
    _ = (a g * (g⁻¹ * x * (g⁻¹)⁻¹) * (a g)⁻¹) * (a g * g⁻¹) := by group
    _ = _ := by rw [h'']; group

end K49

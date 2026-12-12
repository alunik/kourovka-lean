import K49.Transport
import K49.Cocycle
noncomputable section
namespace K49.Transport
variable {G : Type} [Group G] {k : ℕ} {d : Data G k}
variable (t : Transport d)
variable {a b : MulAut G}

include t in
theorem param_exists (ha : FixedN d a) :
    ∃ u : E, ∀ g, d.z (a g * g⁻¹) = u - rho (d.lin g) (d.neg g) u := by
  apply principal d (fun g => d.z (a g * g⁻¹))
  · intro g h
    change d.z (a (g*h) * (g*h)⁻¹) = _
    rw [show a (g*h) * (g*h)⁻¹ = (a g*g⁻¹)*(g*(a h*h⁻¹)*g⁻¹) by rw [map_mul]; group]
    rw [d.z_mul (t.fixedN_diff ha g) (d.c_conj g (t.fixedN_diff ha h)),
        d.z_conj g (t.fixedN_diff ha h)]
  · intro g hg
    simp [ha _ hg]

open Classical in
def param (a : MulAut G) := if ha : FixedN d a then (t.param_exists ha).choose else (0 : E)

def z (a : MulAut G) : E := (2 : ℕ) • t.param a

theorem param_spec (ha : FixedN d a) (g : G) :
    d.z (a g*g⁻¹) = t.param a - rho (d.lin g) (d.neg g) (t.param a) := by
  rw [param, dite_eq_left ha]
  exact (t.param_exists ha).choose_spec g

theorem param_eq (ha : FixedN d a) (u : E)
    (h : ∀ g, d.z (a g*g⁻¹) = u - rho (d.lin g) (d.neg g) u) : t.param a = u :=
  d.cross_unique _ _ fun g => (t.param_spec ha g).symm.trans (h g)

theorem z_mul (ha : FixedN d a) (hb : FixedN d b) : t.z (a*b) = t.z a + t.z b := by
  have hab : FixedN d (a*b) := fun x hx => (congrArg a (hb x hx)).trans (ha x hx)
  suffices t.param (a*b) = t.param a + t.param b by unfold z; rw [this,smul_add]
  apply t.param_eq hab
  intro g
  have h := ha _ (d.cn (t.fixedN_diff hb g))
  rw [map_mul,map_inv] at h
  have he : (a*b) g * g⁻¹ = (b g*g⁻¹)*(a g*g⁻¹) := by
    rw [← h]
    change a (b g)*g⁻¹ = _
    group
  rw [he,d.z_mul (t.fixedN_diff hb g) (t.fixedN_diff ha g), t.param_spec ha, t.param_spec hb, rho_add]
  abel

theorem z_inj (ha : FixedN d a) (hb : FixedN d b) (he : t.z a = t.z b) : a = b := by
  have hh : t.param a = t.param b := nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide) he
  ext g
  refine mul_right_cancel (show a g * g⁻¹ = b g * g⁻¹ from ?_)
  apply d.z_inj (t.fixedN_diff ha g) (t.fixedN_diff hb g)
  rw [t.param_spec ha, t.param_spec hb,hh]

theorem inner_mem {x : G} (hx : d.C x) : FixedN d (MulAut.conj x) := by
  intro g hg
  change x*g*x⁻¹ = _
  rw [← d.central hg hx, mul_inv_cancel_right]

theorem z_inner {x : G} (hx : d.C x) : t.z (MulAut.conj x) = (2 : ℕ) • d.z x := by
  unfold z
  congr 1
  apply t.param_eq (inner_mem hx)
  intro g
  change d.z (x*g*x⁻¹*g⁻¹) = _
  rw [show x*g*x⁻¹*g⁻¹ = x*(g*x⁻¹*g⁻¹) by group,
      d.z_mul hx (d.c_conj g (d.c_inv hx)),d.z_conj g (d.c_inv hx),d.z_inv hx]
  have hn : rho (d.lin g) (d.neg g) (-d.z x) = -rho (d.lin g) (d.neg g) (d.z x) := by
    simpa only [neg_one_smul] using rho_smul (d.lin g) (d.neg g) (-1) (d.z x)
  rw [hn,sub_eq_add_neg]

theorem span (u : E) : ∃ (n : ℕ) (a : MulAut G), 0 < n ∧ FixedN d a ∧ t.z a = n • u := by
  obtain ⟨m,x,hm,hx,he⟩ := d.span u
  exact ⟨2*m,MulAut.conj x,by omega,inner_mem hx,by rw [t.z_inner hx,he,mul_smul]⟩

theorem bound : ∃ n : ℕ, 0 < n ∧ ∀ a, FixedN d a → Den n (t.z a) := by
  obtain ⟨m,hm,he⟩ := d.bound
  obtain ⟨n,hn,hb⟩ := bounded_principal m hm
  refine ⟨n,hn,fun a ha => hb (t.param a) ?_⟩
  intro A
  obtain ⟨g,hg,hb'⟩ := d.onto A
  rw [← hg,← hb',← t.param_spec ha g]
  exact he _ (t.fixedN_diff ha g)

theorem intertwine (a : MulAut G) (g : G) (x : E) :
    rho (t.lin a) (t.neg a) (rho (d.lin g) (d.neg g) x) =
    rho (d.lin (a g)) (d.neg (a g)) (rho (t.lin a) (t.neg a) x) := by
  have h : a * MulAut.conj g = MulAut.conj (a g) * a := by
    ext y
    change a (g*y*g⁻¹) = a g * a y * (a g)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [← rho_mul,← rho_mul,← t.lin_inner,← t.neg_inner,← t.lin_inner (a g),← t.neg_inner (a g),
      ← t.lin_mul,← t.neg_mul,h,t.lin_mul,t.neg_mul]

theorem z_conj (b : MulAut G) (ha : FixedN d a) :
    t.z (b*a*b⁻¹) = rho (t.lin b) (t.neg b) (t.z a) := by
  have hc : FixedN d (b*a*b⁻¹) := by
    intro g hg
    change b (a (b⁻¹ g)) = _
    rw [ha _ (t.mapN b⁻¹ hg)]
    exact b.apply_symm_apply g
  unfold z
  rw [rho_nsmul]
  congr 1
  apply t.param_eq hc
  intro y
  obtain ⟨g,rfl⟩ := b.surjective y
  have he : (b*a*b⁻¹) (b g) * (b g)⁻¹ = b (a g*g⁻¹) := by
    change b (a (b.symm (b g))) * (b g)⁻¹ = _
    rw [b.symm_apply_apply,map_mul,map_inv]
  rw [he,t.space b _ (t.fixedN_diff ha g),t.param_spec ha,rho_sub,t.intertwine]

end K49.Transport

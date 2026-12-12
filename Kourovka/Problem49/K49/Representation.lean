import K49.Tools

noncomputable section
namespace K49

set_option maxHeartbeats 3000000 in
theorem rho_mul (A B : L) (b c : Bool) (x : E) :
    rho (A*B) (xor b c) x = rho A b (rho B c x) := by
  have hp : (A*B) p = (B p).1 • A p + (B p).2 • A q := lin_formula A (B p)
  have hq : (A*B) q = (B q).1 • A p + (B q).2 • A q := lin_formula A (B q)
  have hh : (if xor b c then (-1 : ℚ) else 1) =
      (if b then (-1 : ℚ) else 1) * (if c then (-1 : ℚ) else 1) := by
    cases b <;> cases c <;> norm_num
  ext <;> simp only [rho, hp, hq, det_mul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, hh] <;> simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_id] <;> ring

theorem rho_cancel (A : L) (b : Bool) : Function.Injective (rho A b) := by
  intro x y h
  have ht := congrArg (rho A⁻¹ b) h
  simpa [← rho_mul] using ht

theorem rho_distinguish (A : L) {b c : Bool} (h : ∀ u, rho A b u = rho A c u) : b = c := by
  have t := congrArg (rho A⁻¹ false) (h (0,1,0,0))
  rw [← rho_mul, ← rho_mul, inv_mul_cancel] at t
  cases b <;> cases c <;> first | rfl | norm_num [rho, p, q] at t

def exchange49 : L where
  toFun x := (x.2,x.1)
  invFun x := (x.2,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
def shear49 : L where
  toFun x := (x.1 + x.2,x.2)
  invFun x := (x.1 - x.2,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by ext <;> simp; abel

theorem rho_fixed (x : E) (h : ∀ A : L, rho A false x = x) : x = 0 := by
  obtain ⟨t,h',u,v⟩ := x
  have a := h exchange49
  have b := h shear49
  norm_num [rho,det,D,exchange49,shear49,p,q,Prod.mk.injEq] at a b
  ext <;> simp <;> linarith

namespace Data
variable {G : Type} [Group G] {k : ℕ} (d : Data G k)

theorem compare_sign (A : L) {b c : Bool}
    (h : ∀ x, d.C x → rho A b (d.z x) = rho A c (d.z x)) : b = c := by
  apply rho_distinguish A
  intro u
  obtain ⟨n,x,hn,hx,he⟩ := d.span u
  have ht := h x hx
  rw [he, rho_nsmul, rho_nsmul] at ht
  exact nsmul_right_injective hn.ne' ht

theorem acts_trivially {g : G}
    (hv : ∀ x, d.N x → d.v (g*x*g⁻¹) = d.v x)
    (hz : ∀ x, d.C x → d.z (g*x*g⁻¹) = d.z x) : d.N g := by
  have hl : d.lin g = 1 := by
    ext u : 1
    obtain ⟨x,hx,rfl⟩ := d.v_onto u
    exact (d.v_conj g hx).symm.trans (hv x hx)
  refine (d.n_iff _).mpr ⟨hl, d.compare_sign 1 ?_⟩
  intro x hx
  have h := d.z_conj g hx
  rw [hl, hz x hx] at h
  exact h.symm.trans (rho_one _).symm

theorem c_of_commutes {g : G} (hg : d.N g)
    (hh : ∀ x, d.N x → g*x = x*g) : d.C g := by
  have hd (w : V) : D (d.v g) w = 0 := by
    obtain ⟨x,hx,rfl⟩ := d.v_onto w
    have h := congrArg Prod.fst (d.comm hg hx)
    rw [hh x hx,mul_inv_cancel_right,mul_inv_cancel,d.z_one] at h
    have hp : (k : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
    simpa [e,hp] using h.symm
  have h1 := hd p
  have h2 := hd q
  simp [D,p,q] at h1 h2
  exact (d.c_iff g).mpr ⟨hg, Prod.ext h2 h1⟩

theorem noFixed (t : E) (h : ∀ g, rho (d.lin g) (d.neg g) t = t) : t = 0 := by
  apply rho_fixed
  intro A
  obtain ⟨g,ha,hb⟩ := d.onto A
  simpa [ha,hb] using h g

theorem cross_unique (u v : E)
    (h : ∀ g, u - rho (d.lin g) (d.neg g) u = v - rho (d.lin g) (d.neg g) v) : u = v := by
  apply sub_eq_zero.mp
  apply d.noFixed
  intro g
  rw [rho_sub]
  have hh := h g
  calc
    _ = u - v - ((u - rho (d.lin g) (d.neg g) u) - (v - rho (d.lin g) (d.neg g) v)) := by abel
    _ = _ := by rw [hh, sub_self, sub_zero]
end Data
end K49

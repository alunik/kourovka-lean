import K49.Intrinsic
import K49.Representation

/-!
The action of a group automorphism on the rank-two quotient determines
its action on the centre up to an overall sign on the traceless summand.
We first pass to rational coordinates on the centre, use the squares of
two shears to pin down the commutant, and finally use the denominator
bound to determine which scalars act invertibly on the lattice.
-/
noncomputable section

/-! Extending the action on the centre to the rational vector space.
Only finite-index containment of individual cyclic groups is used here. -/

namespace K49.Rigidity
variable {G : Type} [Group G] {k : ℕ}

theorem cancel {n : ℕ} (hn : 0 < n) {x y : E} (h : n • x = n • y) : x = y := by
  apply smul_right_injective E (show (n : ℚ) ≠ 0 by positivity)
  simpa only [Nat.cast_smul_eq_nsmul] using h

private theorem powC (d : Data G k) {x : G} (hx : d.C x) (n : ℕ) :
    d.C (x^n) ∧ d.z (x^n) = n • d.z x := by
  induction n with
  | zero => simp [d.c_one]
  | succ n ih =>
    rw [pow_succ, d.z_mul ih.1 hx, ih.2, succ_nsmul]
    exact ⟨d.c_mul ih.1 hx, rfl⟩

theorem extend (d : Data G k) (a : MulAut G) (ha : ∀ x, d.C x → d.C (a x)) :
    ∃ f : E →ₗ[ℚ] E, ∀ x, d.C x → f (d.z x) = d.z (a x) := by
  have lift (u : E) : ∃ v : E, ∀ (m : ℕ) (g : G), 0 < m → d.C g →
      d.z g = m • u → d.z (a g) = m • v := by
    obtain ⟨n, x, hn, hx, hxu⟩ := d.span u
    refine ⟨(n:ℚ)⁻¹ • d.z (a x), ?_⟩
    intro m g _ hg hgu
    have eq : g^n = x^m := by
      apply d.z_inj (powC d hg n).1 (powC d hx m).1
      rw [(powC d hg n).2, (powC d hx m).2, hxu, hgu, smul_comm n m]
    have eh := congrArg (fun h => d.z (a h)) eq
    rw [map_pow, map_pow, (powC d (ha g hg) n).2, (powC d (ha x hx) m).2] at eh
    have undo : n • ((n : ℚ)⁻¹ • d.z (a x)) = d.z (a x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity : (n:ℚ) ≠ 0)]
    apply cancel hn
    rw [eh, smul_comm n m, undo]
  choose f hf using lift
  have hadd (u v : E) : f (u+v) = f u + f v := by
    obtain ⟨m,x,hm,hx,hxu⟩ := d.span u
    obtain ⟨n,y,hn,hy,hyv⟩ := d.span v
    have hu : d.z (x^n) = (m*n) • u := by
      rw [(powC d hx n).2, hxu, mul_comm m n, mul_smul]
    have hv : d.z (y^m) = (m*n) • v := by
      rw [(powC d hy m).2, hyv, mul_smul]
    have cx := (powC d hx n).1
    have cy := (powC d hy m).1
    have huv : d.z (x^n*y^m) = (m*n) • (u + v) := by
      rw [d.z_mul cx cy, hu, hv, smul_add]
    have hmn := Nat.mul_pos hm hn
    apply cancel hmn
    rw [← hf _ _ _ hmn (d.c_mul cx cy) huv, map_mul, d.z_mul (ha _ cx) (ha _ cy),
      hf _ _ _ hmn cx hu, hf _ _ _ hmn cy hv, smul_add]
  have hz : f 0 = 0 := by
    exact add_left_cancel ((hadd 0 0).symm.trans (by rw [zero_add, add_zero]))
  let F : E →+ E := { toFun := f, map_add' := hadd, map_zero' := hz }
  refine ⟨F.toRatLinearMap, ?_⟩
  intro x hx
  change f (d.z x) = d.z (a x)
  simpa only [one_smul] using (hf (d.z x) 1 x Nat.one_pos hx (one_smul ℕ _).symm).symm

end K49.Rigidity

/-! The commutant on the centre is determined by two squared shears. -/

namespace K49.Rigidity

def upper : L where
  toFun v := (v.1+v.2,v.2)
  invFun v := (v.1-v.2,v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by ext <;> simp; ring

def lower : L where
  toFun v := (v.1,v.2+v.1)
  invFun v := (v.1,v.2-v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by ext <;> simp; ring

def up (x : E) : E :=
  (x.1, x.2.1 + 2*x.2.2.2, x.2.2.1 - 4*x.2.2.2 - 4*x.2.1, x.2.2.2)
def down (x : E) : E :=
  (x.1, x.2.1 - 2*x.2.2.1, x.2.2.1, x.2.2.2 - 4*x.2.2.1 + 4*x.2.1)

theorem upper_rho (x : E) : rho (upper * upper) false x = up x := by
  have hp : (upper * upper) p = (1,0) := by
    change ((1:ℤ)+0+0,(0:ℤ)) = (1,0)
    norm_num
  have hq : (upper * upper) q = (2,1) := by
    change ((0:ℤ)+1+1,(1:ℤ)) = (2,1)
    norm_num
  ext <;> norm_num [rho, up, det, D, hp, hq]

theorem lower_rho (x : E) : rho (lower * lower) false x = down x := by
  have hp : (lower * lower) p = (1,2) := by
    change ((1:ℤ),(0:ℤ)+1+1) = (1,2)
    norm_num
  have hq : (lower * lower) q = (0,1) := by
    change ((0:ℤ),(1:ℤ)+0+0) = (0,1)
    norm_num
  ext <;> norm_num [rho, down, det, D, hp, hq]

def diagE : E := (0,1,0,0)
def rightE : E := (0,0,1,0)
def leftE : E := (0,0,0,1)
def scale (r : ℚ) (x : E) : E := (x.1,r*x.2.1,r*x.2.2.1,r*x.2.2.2)

set_option maxHeartbeats 600000 in
private theorem coeffs (h u v : E)
    (hu : u = up u) (hv : v = down v)
    (h₁ : h - (4:ℚ) • u = up h)
    (h₂ : h + (4:ℚ) • v = down h)
    (h₃ : v + (2:ℚ) • h - (4:ℚ) • u = up v) :
    h = h.2.1 • diagE ∧ u = h.2.1 • rightE ∧ v = h.2.1 • leftE := by
  rcases h with ⟨h0,h1,h2,h3⟩
  rcases u with ⟨u0,u1,u2,u3⟩
  rcases v with ⟨v0,v1,v2,v3⟩
  simp [up,down,smul_eq_mul,Prod.ext_iff] at hu hv h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [diagE,rightE,leftE] <;> linarith

theorem commutant (f : E →ₗ[ℚ] E) (he : f e = e)
    (hu : ∀ x, f (up x) = up (f x)) (hd : ∀ x, f (down x) = down (f x)) :
    ∃ r : ℚ, ∀ x, f x = scale r x := by
  have i₀ : up rightE = rightE := by ext <;> norm_num [up,rightE]
  have i₁ : down leftE = leftE := by ext <;> norm_num [down,leftE]
  have i₂ : up diagE = diagE - (4:ℚ) • rightE := by
    ext <;> norm_num [up,diagE,rightE]
  have i₃ : down diagE = diagE + (4:ℚ) • leftE := by
    ext <;> norm_num [down,diagE,leftE]
  have i₄ : up leftE = leftE + (2:ℚ) • diagE - (4:ℚ) • rightE := by
    ext <;> norm_num [up,diagE,rightE,leftE]
  obtain ⟨h,u,v⟩ := coeffs (f diagE) (f rightE) (f leftE)
    (by simpa only [i₀] using hu rightE)
    (by simpa only [i₁] using hd leftE)
    (by simpa only [i₂,map_sub,map_smul] using hu diagE)
    (by simpa only [i₃,map_add,map_smul] using hd diagE)
    (by simpa only [i₄,map_sub,map_add,map_smul] using hu leftE)
  refine ⟨(f diagE).2.1, ?_⟩
  intro x
  have hx : x = x.1 • e + x.2.1 • diagE + x.2.2.1 • rightE + x.2.2.2 • leftE := by
    ext <;> simp [e,diagE,rightE,leftE]
  calc
    f x = f (x.1 • e + x.2.1 • diagE + x.2.2.1 • rightE + x.2.2.2 • leftE) :=
      congrArg f hx
    _ = _ := by
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        he, u, v, h]
      ext <;> simp [scale,e,diagE,rightE,leftE] <;> ring

end K49.Rigidity

/-! A rational scalar inducing a bijection of a nonzero discrete subgroup of
the line has absolute value one. We apply this to one coordinate of the centre. -/

namespace K49.Rigidity

private theorem scalar_abs {G : Type} [Group G] (C : G → Prop) (a : MulAut G)
    (ha : ∀ x, C x → C (a x)) (ha' : ∀ x, C x → C (a.symm x))
    (w : G → ℚ) (hw : ∀ x, C x → ∃ n : ℕ, |w x| = (n:ℚ))
    (hnz : ∃ x, C x ∧ w x ≠ 0) (r : ℚ)
    (hr : ∀ x, C x → w (a x) = r * w x) : |r| = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x, C x ∧ |w x| = (n:ℚ) := by
    obtain ⟨x,hx,hne⟩ := hnz
    obtain ⟨n,hn⟩ := hw x hx
    have hnp : 0 < (n:ℚ) := hn ▸ abs_pos.mpr hne
    exact ⟨n,by exact_mod_cast hnp,x,hx,hn⟩
  let n := Nat.find hex
  obtain ⟨hn,x,hx,hxn⟩ := Nat.find_spec hex
  have hnp : 0 < (n:ℚ) := by exact_mod_cast hn
  have hxp : 0 < |w x| := hxn.symm ▸ hnp
  have minimal (y : G) (hy : C y) (hne : w y ≠ 0) : |w x| ≤ |w y| := by
    obtain ⟨m,hm⟩ := hw y hy
    have hmp : 0 < (m:ℚ) := hm ▸ abs_pos.mpr hne
    have hnm : Nat.find hex ≤ m :=
      Nat.find_min' hex ⟨by exact_mod_cast hmp,y,hy,hm⟩
    rw [hxn, hm]
    exact_mod_cast hnm
  have hinv := hr (a.symm x) (ha' _ hx)
  rw [a.apply_symm_apply] at hinv
  have hprod : r * w (a.symm x) ≠ 0 := hinv ▸ abs_pos.mp hxp
  have hrne : r ≠ 0 := left_ne_zero_of_mul hprod
  have hi := minimal (a.symm x) (ha' _ hx) (right_ne_zero_of_mul hprod)
  have alo := minimal (a x) (ha _ hx) (by rw [hr x hx]; exact mul_ne_zero hrne (abs_pos.mp hxp))
  rw [hr x hx, abs_mul] at alo
  have ahi : |r| * |w x| ≤ |w x| := by
    calc
      |r| * |w x| ≤ |r| * |w (a.symm x)| := mul_le_mul_of_nonneg_left hi (abs_nonneg r)
      _ = |w x| := by rw [← abs_mul, ← hinv]
  apply mul_right_cancel₀ hxp.ne'
  rw [one_mul]
  exact le_antisymm ahi alo

theorem scale_sign {G : Type} [Group G] {k : ℕ} (d : Data G k) (a : MulAut G)
    (ha : ∀ x, d.C x → d.C (a x)) (ha' : ∀ x, d.C x → d.C (a.symm x))
    (r : ℚ) (hr : ∀ x, d.C x → (d.z (a x)).2.1 = r * (d.z x).2.1) :
    r = 1 ∨ r = -1 := by
  obtain ⟨m, hm, hb⟩ := d.bound
  let w (x : G) := (m : ℚ) * (d.z x).2.1
  have hw (x : G) (hx : d.C x) : ∃ n : ℕ, |w x| = (n:ℚ) := by
    obtain ⟨_,b,_,_,h⟩ := hb x hx
    have hwx : w x = (b:ℚ) := by
      simpa [w, nsmul_eq_mul] using congrArg (fun z : E => z.2.1) h
    exact ⟨b.natAbs, by rw [hwx, Nat.cast_natAbs, Int.cast_abs]⟩
  have hnz : ∃ x, d.C x ∧ w x ≠ 0 := by
    obtain ⟨n,x,hn,hx,hz⟩ := d.span (0,1,0,0)
    refine ⟨x,hx,?_⟩
    simp [w,hz,nsmul_eq_mul,hn.ne',hm.ne']
  have rw' (x : G) (hx : d.C x) : w (a x) = r * w x := by
    simp only [w, hr x hx]
    ring
  have hs := scalar_abs d.C a ha ha' w hw hnz r rw'
  rcases le_total 0 r with h|h
  · exact Or.inl ((abs_of_nonneg h).symm.trans hs)
  · rw [abs_of_nonpos h] at hs
    right
    linarith

end K49.Rigidity

/-! Following the action on the rank-two quotient forces the action on the
centre, with just one possible additional sign on the traceless summand. -/
namespace K49
open Rigidity

namespace Data
variable {G : Type} [Group G] {k : ℕ} (d : Data G k)

private theorem normalized_action (a : MulAut G)
    (ha : ∀ x, d.N x → d.v (a x) = d.v x) :
    ∃ b : Bool, ∀ x, d.C x → d.z (a x) = rho 1 b (d.z x) := by
  obtain ⟨f,hf⟩ := Rigidity.extend d a (fun _ hx => d.mapC d a hx)
  have he : f e = e := by
    obtain ⟨x,hx,hp⟩ := d.v_onto p
    obtain ⟨y,hy,hq⟩ := d.v_onto q
    have eq := hf _ (d.c_comm hx hy)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      d.comm (d.mapN d a hx) (d.mapN d a hy), d.comm hx hy, ha x hx, ha y hy, hp, hq] at eq
    apply smul_right_injective E (show (k:ℚ) ≠ 0 by exact_mod_cast d.pos.ne')
    simpa [D,p,q] using eq
  have hlin (g : G) : d.lin (a g) = d.lin g := by
    apply AddEquiv.ext
    intro v
    obtain ⟨x,hx,rfl⟩ := d.v_onto v
    have eq := ha _ (d.n_conj g hx)
    rw [map_mul, map_mul, map_inv, d.v_conj _ (d.mapN d a hx),
        d.v_conj _ hx, ha _ hx] at eq
    exact eq
  have hsq (T : L) (u : E) :
      f (rho (T*T) false u) = rho (T*T) false (f u) := by
    obtain ⟨g,hg,_⟩ := d.onto T
    obtain ⟨n,x,hn,hx,hz⟩ := d.span u
    have eq := hf _ (d.c_conj (g*g) hx)
    have hl : d.lin (g*g) = T*T := by rw [d.lin_mul, hg]
    have hb : d.neg (g*g) = false := by rw [d.neg_mul]; simp
    have hab : d.neg (a (g*g)) = false := by rw [map_mul, d.neg_mul]; simp
    rw [map_mul a _ ((g*g)⁻¹), map_mul a (g*g) x, map_inv,
      d.z_conj _ (d.mapC d a hx), d.z_conj _ hx, hlin, hl, hb, hab, ← hf x hx, hz,
      rho_nsmul, map_nsmul, map_nsmul, rho_nsmul] at eq
    exact Rigidity.cancel hn eq
  obtain ⟨r,hr⟩ := commutant f he
    (fun x => by simpa only [upper_rho] using hsq upper x)
    (fun x => by simpa only [lower_rho] using hsq lower x)
  have hscale (x : G) (hx : d.C x) : d.z (a x) = scale r (d.z x) :=
    (hf _ hx).symm.trans (hr _)
  have hs := scale_sign d a (fun _ hx => d.mapC d a hx)
    (fun _ hx => d.mapC d a.symm hx) r (fun x hx => by rw [hscale x hx]; rfl)
  rcases hs with rfl|rfl
  · refine ⟨false, ?_⟩
    intro x hx
    rw [hscale _ hx, rho_one]
    ext <;> simp [scale]
  · refine ⟨true, ?_⟩
    intro x hx
    rw [hscale _ hx]
    ext <;> simp [scale,rho,p,q]

theorem action (a : MulAut G) (A : L)
    (ha : ∀ x, d.N x → d.v (a x) = A (d.v x)) :
    ∃ b : Bool, ∀ x, d.C x → d.z (a x) = rho A b (d.z x) := by
  obtain ⟨g,hg,hb⟩ := d.onto A
  let t : MulAut G := MulAut.conj g⁻¹ * a
  have ht (x : G) (hx : d.N x) : d.v (t x) = d.v x := by
    change d.v (g⁻¹ * a x * (g⁻¹)⁻¹) = d.v x
    rw [d.v_conj _ (d.mapN d a hx), d.lin_inv, hg, ha _ hx]
    exact A.symm_apply_apply _
  obtain ⟨b,h⟩ := d.normalized_action t ht
  refine ⟨b, ?_⟩
  intro x hx
  have eq := h x hx
  change d.z (g⁻¹ * a x * (g⁻¹)⁻¹) = _ at eq
  rw [d.z_conj _ (d.mapC d a hx),d.lin_inv,hg,d.neg_inv,hb] at eq
  apply rho_cancel A⁻¹ false
  rw [eq, ← rho_mul, inv_mul_cancel]
  simp

end Data
end K49

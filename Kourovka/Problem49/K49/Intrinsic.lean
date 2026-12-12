import K49.Tools

/-! A nonzero integral vector has an orbit spanning the rational plane.
We only need the consequence that the orbit has trivial pointwise stabilizer. -/

namespace K49.Intrinsic

private def rotate : L where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp [add_comm]

private theorem cancelScale {m : ℤ} (hm : m ≠ 0) {v w : V}
    (h : m • v = m • w) : v = w := by
  apply Prod.ext
  · have hf := congrArg Prod.fst h
    simp [zsmul_eq_mul] at hf
    exact hf.resolve_right hm
  · have hs := congrArg Prod.snd h
    simp [zsmul_eq_mul] at hs
    exact hs.resolve_right hm

theorem orbit {A : L} (ha : A ≠ 1) {v : V} (hv : v ≠ 0) :
    ∃ T : L, A (T v) ≠ T v := by
  by_contra! h
  apply ha
  have h0 : A v = v := h 1
  have hr := h rotate
  have hpos : v.1*v.1 + v.2*v.2 ≠ 0 := by
    intro hz
    apply hv
    have h1 : v.1*v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2*v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext (by simpa [mul_eq_zero] using h1) (by simpa [mul_eq_zero] using h2)
  have vp : (v.1*v.1 + v.2*v.2) • p = v.1 • v - v.2 • rotate v := by
    change _ = v.1 • v - v.2 • ((-v.2,v.1) : V)
    ext <;> simp [p, zsmul_eq_mul]; ring
  have vq : (v.1*v.1 + v.2*v.2) • q = v.2 • v + v.1 • rotate v := by
    change _ = v.2 • v + v.1 • ((-v.2,v.1) : V)
    ext <;> simp [q, zsmul_eq_mul] <;> ring
  have hp : A p = p := by
    apply cancelScale hpos
    rw [← map_zsmul, vp, map_sub, map_zsmul, map_zsmul, h0, hr]
  have hq : A q = q := by
    apply cancelScale hpos
    rw [← map_zsmul, vq, map_add, map_zsmul, map_zsmul, h0, hr]
  apply AddEquiv.ext
  intro u
  change A u = u
  have hu : u.1 • p + u.2 • q = u := by
    ext <;> simp [p, q]
  exact (congrArg A hu.symm).trans (by rw [map_add, map_zsmul, map_zsmul, hp, hq, hu])

end K49.Intrinsic

/-!
The subgroup N can be detected by a short iterated-commutator identity.
Its centre and vector quotient are therefore intrinsic. The stage coefficient
is recovered integrally by taking roots of commutators in the centre.
-/
noncomputable section

namespace K49
namespace Intrinsic

variable {G H : Type} [Group G] [Group H] {k l : ℕ}

private def br (x y : G) : G := x*y*x⁻¹*y⁻¹

private theorem br_trivial {x y : G} (h : x*y = y*x) : br x y = 1 := by
  unfold br
  rw [h, mul_assoc y x, mul_inv_cancel, mul_one, mul_inv_cancel]

private theorem br_in (d : Data G k) (x : G) {y : G} (hy : d.N y) :
    d.N (br x y) := d.n_mul (d.n_conj x hy) (d.n_inv hy)

private theorem br_val (d : Data G k) (x : G) {y : G} (hy : d.N y) :
    d.v (br x y) = d.lin x (d.v y) - d.v y := by
  unfold br
  rw [d.v_mul (d.n_conj x hy) (d.n_inv hy), d.v_conj x hy, d.v_inv hy, sub_eq_add_neg]

/-- Commuting once lands in N, twice in C and three times at the identity,
even allowing arbitrary conjugations between successive commutations. -/
private theorem vanish (d : Data G k) {x : G} (hx : d.N x) (y g h : G) :
    br x (h * br x (g * br x y * g⁻¹) * h⁻¹) = 1 := by
  have h₁ : d.N (br x y) := by
    simpa only [br, mul_assoc] using d.n_mul hx (d.n_conj y (d.n_inv hx))
  have h₂ : d.C (br x (g * br x y * g⁻¹)) := d.c_comm hx (d.n_conj g h₁)
  exact br_trivial (d.central hx (d.c_conj h h₂))

private theorem transported (d : Data G k) (a : G ≃* H) {x : G} (hx : d.N x)
    (y g h : H) :
    br (a x) (h * br (a x) (g * br (a x) y * g⁻¹) * h⁻¹) = 1 := by
  obtain ⟨y',rfl⟩ := a.surjective y
  obtain ⟨g',rfl⟩ := a.surjective g
  obtain ⟨h',rfl⟩ := a.surjective h
  simpa only [br, map_mul, map_inv, map_one] using congrArg a (vanish d hx y' g' h')

private theorem progress (d : Data G k) {x y : G} (hx : d.lin x ≠ 1)
    (hy : d.N y) (hv : d.v y ≠ 0) :
    ∃ g, d.N (br x (g*y*g⁻¹)) ∧ d.v (br x (g*y*g⁻¹)) ≠ 0 := by
  obtain ⟨T,ht⟩ := orbit hx hv
  obtain ⟨g,hg,_⟩ := d.onto T
  refine ⟨g,br_in d x (d.n_conj g hy),?_⟩
  rw [br_val d x (d.n_conj g hy),d.v_conj g hy,hg]
  exact sub_ne_zero.mpr ht

theorem mapLin (d : Data G k) (d' : Data H l) (a : G ≃* H) {x : G} (hx : d.N x) :
    d'.lin (a x) = 1 := by
  by_contra h
  obtain ⟨z,hz,hp⟩ := d'.v_onto p
  have hv : d'.v z ≠ 0 := by rw [hp]; simp [p]
  obtain ⟨f,h₁,v₁⟩ := progress d' h hz hv
  obtain ⟨g,h₂,v₂⟩ := progress d' h h₁ v₁
  obtain ⟨j,_,v₃⟩ := progress d' h h₂ v₂
  apply v₃
  rw [transported d a hx (f*z*f⁻¹) g j, d'.v_one]

private theorem flip (d : Data G k) {x : G} (hl : d.lin x = 1) (hb : d.neg x = true)
    {y : G} (hy : d.C y) :
    d.C (br x y) ∧ (d.z (br x y)).2.1 = -2 * (d.z y).2.1 := by
  refine ⟨d.c_mul (d.c_conj x hy) (d.c_inv hy),?_⟩
  unfold br
  rw [d.z_mul (d.c_conj x hy) (d.c_inv hy), d.z_conj x hy, d.z_inv hy, hl, hb]
  simp [rho, p, q]
  ring

theorem mapNeg (d : Data G k) (d' : Data H l) (a : G ≃* H) {x : G} (hx : d.N x) :
    d'.neg (a x) = false := by
  have hl := mapLin d d' a hx
  cases hb : d'.neg (a x) with
  | false => rfl
  | true =>
    obtain ⟨m,y,hm,hy,hz⟩ := d'.span (0,1,0,0)
    obtain ⟨h₁,u₁⟩ := flip d' hl hb hy
    obtain ⟨h₂,u₂⟩ := flip d' hl hb h₁
    obtain ⟨_,u₃⟩ := flip d' hl hb h₂
    have h₃ : br (a x) (br (a x) (br (a x) y)) = 1 := by
      simpa only [one_mul,inv_one,mul_one] using transported d a hx y 1 1
    have hz' : (d'.z y).2.1 = (m : ℚ) := by
      rw [hz]
      change m • (1 : ℚ) = (m : ℚ)
      simp
    rw [h₃,d'.z_one,u₂,u₁,hz'] at u₃
    have hm' : (m : ℚ) > 0 := by exact_mod_cast hm
    change (0 : ℚ) = _ at u₃
    linarith

end Intrinsic

namespace Data
variable {G H : Type} [Group G] [Group H] {k l : ℕ} (d : Data G k) (d' : Data H l)

theorem mapN (a : G ≃* H) {x : G} (hx : d.N x) : d'.N (a x) :=
  (d'.n_iff _).mpr ⟨Intrinsic.mapLin d d' a hx, Intrinsic.mapNeg d d' a hx⟩

private theorem centralCriterion {x : G} (hx : d.N x)
    (h : ∀ y, d.N y → x*y = y*x) : d.C x := by
  refine (d.c_iff x).mpr ⟨hx,?_⟩
  have hD (w : V) : D (d.v x) w = 0 := by
    obtain ⟨y,hy,rfl⟩ := d.v_onto w
    have hc := d.comm hx hy
    have hh : x*y*x⁻¹*y⁻¹ = 1 := Intrinsic.br_trivial (h y hy)
    rw [hh,d.z_one] at hc
    have hz := congrArg Prod.fst hc.symm
    have hk : (k : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
    have he : (k : ℚ) * (D (d.v x) (d.v y) : ℚ) = 0 := by simpa [e] using hz
    exact_mod_cast (mul_eq_zero.mp he).resolve_left hk
  exact Prod.ext (by simpa [D,q] using hD q) (by simpa [D,p] using hD p)

theorem mapC (a : G ≃* H) {x : G} (hx : d.C x) : d'.C (a x) := by
  apply d'.centralCriterion (d.mapN d' a (d.cn hx))
  intro y hy
  have hn := d'.mapN d a.symm hy
  simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg a (d.central hn hx).symm

private theorem vectorMap (a : G ≃* H) :
    ∃ f : V →+ V, ∀ x, d.N x → d'.v (a x) = f (d.v x) := by
  have respect {x y : G} (hx : d.N x) (hy : d.N y) (he : d.v x = d.v y) :
      d'.v (a x) = d'.v (a y) := by
    have hz : d.C (x*y⁻¹) := by
      refine (d.c_iff _).mpr ⟨d.n_mul hx (d.n_inv hy),?_⟩
      rw [d.v_mul hx (d.n_inv hy), d.v_inv hy,he,add_neg_cancel]
    have h := d'.cv (d.mapC d' a hz)
    have hy' := d.mapN d' a hy
    rw [map_mul, map_inv, d'.v_mul (d.mapN d' a hx) (d'.n_inv hy'), d'.v_inv hy'] at h
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  choose s ns vs using d.v_onto
  let f : V → V := fun v => d'.v (a (s v))
  have eqf (x : G) (hx : d.N x) : d'.v (a x) = f (d.v x) :=
    respect hx (ns _) (vs _).symm
  have addf (u v : V) : f (u + v) = f u + f v := by
    have h := eqf (s u * s v) (d.n_mul (ns u) (ns v))
    rw [map_mul, d'.v_mul (d.mapN d' a (ns u)) (d.mapN d' a (ns v)),
      d.v_mul (ns u) (ns v),vs,vs] at h
    exact h.symm
  exact ⟨AddMonoidHom.mk' f addf,eqf⟩

theorem induced (a : G ≃* H) :
    ∃ A : L, ∀ x, d.N x → d'.v (a x) = A (d.v x) := by
  obtain ⟨f,hf⟩ := d.vectorMap d' a
  obtain ⟨g,hg⟩ := d'.vectorMap d a.symm
  have hgf : Function.LeftInverse g f := by
    intro v
    obtain ⟨x,hx,rfl⟩ := d.v_onto v
    rw [← hf x hx, ← hg _ (d.mapN d' a hx), MulEquiv.symm_apply_apply]
  have hfg : Function.RightInverse g f := by
    intro v
    obtain ⟨y,hy,rfl⟩ := d'.v_onto v
    rw [← hg y hy, ← hf _ (d'.mapN d a.symm hy), MulEquiv.apply_symm_apply]
  exact ⟨{toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, map_add' := map_add f},hf⟩

private theorem centrePower {x : G} (hx : d.C x) (n : ℕ) :
    d.C (x^n) ∧ d.z (x^n) = (n : ℚ) • d.z x := by
  induction n with
  | zero => simp [d.c_one]
  | succ n ih =>
    rw [pow_succ]
    refine ⟨d.c_mul ih.1 hx, ?_⟩
    rw [d.z_mul ih.1 hx, ih.2, Nat.cast_succ, add_smul, one_smul]

include d d' in
/-- Each commutator has a kth root in C. Transferring this to a pair giving
a primitive determinant in the target forces divisibility of the coefficients. -/
private theorem coefficientDvd (a : G ≃* H) : k ∣ l := by
  obtain ⟨u,hu,hp⟩ := d'.v_onto p
  obtain ⟨w,hw,hq⟩ := d'.v_onto q
  have hx := d'.mapN d a.symm hu
  have hy := d'.mapN d a.symm hw
  let r := D (d.v (a.symm u)) (d.v (a.symm w))
  obtain ⟨t,ht,htz⟩ := (d.axis (r : ℚ)).mpr ⟨r,rfl⟩
  have hpow := d.centrePower ht k
  have hcomm : a.symm u * a.symm w * (a.symm u)⁻¹ * (a.symm w)⁻¹ = t^k := by
    apply d.z_inj (d.c_comm hx hy) hpow.1
    rw [d.comm hx hy, hpow.2, htz, smul_smul]
  have hcomm' : u*w*u⁻¹*w⁻¹ = (a t)^k := by
    simpa only [map_mul, map_inv, map_pow, MulEquiv.apply_symm_apply] using congrArg a hcomm
  have ht' := d.mapC d' a ht
  have hval : (k : ℚ) • d'.z (a t) = (l : ℚ) • e := by
    rw [← (d'.centrePower ht' k).2, ← hcomm',d'.comm hu hw,hp,hq]
    simp [D,p,q]
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast d.pos.ne'
  have haxis : d'.z (a t) = ((l : ℚ)/k) • e := by
    calc
      _ = (k : ℚ)⁻¹ • ((k : ℚ) • d'.z (a t)) := (inv_smul_smul₀ hk _).symm
      _ = _ := by rw [hval,smul_smul,div_eq_mul_inv,mul_comm]
  obtain ⟨m,hm⟩ := (d'.axis _).mp ⟨a t,ht',haxis⟩
  have hi : (l : ℤ) = m * (k : ℤ) := by exact_mod_cast (div_eq_iff hk).mp hm
  exact Int.natCast_dvd_natCast.mp ⟨m,hi.trans (mul_comm _ _)⟩

include d d' in
theorem unique (a : G ≃* H) : k = l :=
  Nat.dvd_antisymm (d.coefficientDvd d' a) (d'.coefficientDvd d a.symm)

end Data
end K49

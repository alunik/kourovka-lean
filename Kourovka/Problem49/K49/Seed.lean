import K49.Tools

/-!
The integral group in §1.  Its elements have the three successive coordinates of
the central series.  The two horizontal generators alone determine any map to
a group with unique twelfth roots.
-/

noncomputable section
namespace K49
set_option autoImplicit false

namespace Seed
open scoped commutatorElement

@[ext] structure G where
  v : V
  t : ℤ
  z : V

def product (x y : G) : G :=
  ⟨x.v + y.v, x.t + y.t + 6 * D x.v y.v,
    x.z + y.z + (6 * y.t) • x.v - (6 * x.t) • y.v +
    (12 * D x.v y.v) • (x.v - y.v)⟩

instance : Group G where
  one := ⟨0,0,0⟩
  mul := product
  inv x := ⟨-x.v,-x.t,-x.z⟩
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    ext <;> simp [product, D] <;> ring
  one_mul x := by
    change product ⟨0,0,0⟩ x = x
    ext <;> simp [product, D]
  mul_one x := by
    change product x ⟨0,0,0⟩ = x
    ext <;> simp [product, D]
  inv_mul_cancel x := by
    change product ⟨-x.v,-x.t,-x.z⟩ x = ⟨0,0,0⟩
    have h : D (-x.v) x.v = 0 := by simp [D]; ring
    ext <;> simp [product, h]

@[simp] lemma v_mul (x y : G) : (x*y).v = x.v + y.v := rfl
@[simp] lemma t_mul (x y : G) : (x*y).t = x.t + y.t + 6 * D x.v y.v := rfl
lemma z_mul (x y : G) : (x*y).z = x.z + y.z + (6 * y.t) • x.v - (6 * x.t) • y.v +
    (12 * D x.v y.v) • (x.v - y.v) := rfl
@[simp] lemma v_one : (1 : G).v = 0 := rfl
@[simp] lemma t_one : (1 : G).t = 0 := rfl
@[simp] lemma z_one : (1 : G).z = 0 := rfl
@[simp] lemma v_inv (x : G) : (x⁻¹).v = -x.v := rfl
@[simp] lemma t_inv (x : G) : (x⁻¹).t = -x.t := rfl
@[simp] lemma z_inv (x : G) : (x⁻¹).z = -x.z := rfl

lemma pow_coord (x : G) (n : ℕ) :
    x ^ n = ⟨(n : ℤ) • x.v, n * x.t, (n : ℤ) • x.z⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [z_mul, D] <;> ring

lemma zpow_coord (x : G) (n : ℤ) :
    x ^ n = ⟨n • x.v, n * x.t, n • x.z⟩ := by
  cases n with
  | ofNat n => simp [pow_coord]
  | negSucc n =>
    rw [zpow_negSucc, pow_coord]
    ext <;> simp [Int.negSucc_eq] <;> ring

lemma v_comm (x y : G) : (⁅x,y⁆).v = 0 := by
  simp [commutatorElement_def]

lemma t_comm (x y : G) : (⁅x,y⁆).t = 12 * D x.v y.v := by
  simp [commutatorElement_def, D]
  ring

def horizontal (v : V) : G := ⟨v,0,0⟩
def middle : G := ⟨0,1,0⟩
def central (z : V) : G := ⟨0,0,z⟩

lemma comm_vertical (x y : G) (hy : y.v = 0) :
    ⁅x,y⁆ = central ((12 * y.t) • x.v) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  ext <;> simp [z_mul, central, D, hy] <;> ring

lemma nilpotent : Group.IsNilpotent G := by
  refine ⟨3, top_unique ?_⟩
  intro x _
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro y
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro w
  rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
  intro u
  have hv := v_comm ⁅x,y⁆ w
  have ht : (⁅⁅x,y⁆, w⁆).t = 0 := by simp [t_comm, v_comm, D]
  exact commutatorElement_eq_one_iff_mul_comm.mp (by
    rw [comm_vertical _ _ hv, ht]
    ext <;> simp [central])

instance : HasUniqueRoots G where
  pow_left_injective n hn x y h := by
    change x ^ n = y ^ n at h
    rw [pow_coord, pow_coord] at h
    have h' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    apply G.ext
    · apply nsmul_right_injective hn
      simpa using congrArg G.v h
    · exact mul_left_cancel₀ h' (congrArg G.t h)
    · apply nsmul_right_injective hn
      simpa using congrArg G.z h

lemma central_span (H : Subgroup G) (hp : central p ∈ H) (hq : central q ∈ H)
    (u : V) : central u ∈ H := by
  have h : central p ^ u.1 * central q ^ u.2 = central u := by
    rw [zpow_coord, zpow_coord]
    ext <;> simp [z_mul, central, D, p, q]
  rw [← h]
  exact H.mul_mem (H.zpow_mem hp _) (H.zpow_mem hq _)

theorem generate (H : Subgroup G)
    (hp : horizontal p ∈ H) (hq : horizontal q ∈ H)
    (ht : middle ∈ H) (hzp : central p ∈ H) (hzq : central q ∈ H)
    (x : G) : x ∈ H := by
  have hvert (y : G) (hy : y.v = 0) : y ∈ H := by
    have h : middle ^ y.t * central y.z = y := by
      rw [zpow_coord]
      ext <;> simp [z_mul, middle, central, D, hy]
    rw [← h]
    exact H.mul_mem (H.zpow_mem ht _) (central_span _ hzp hzq _)
  let w := horizontal p ^ x.v.1 * horizontal q ^ x.v.2
  have hw : w ∈ H := H.mul_mem (H.zpow_mem hp _) (H.zpow_mem hq _)
  have hwv : w.v = x.v := by
    dsimp [w]
    rw [zpow_coord, zpow_coord]
    ext <;> simp [horizontal, p, q]
  have h := H.mul_mem hw (hvert (w⁻¹*x) (by simp [hwv]))
  rwa [mul_inv_cancel_left] at h

theorem finite_generation : Group.FG G := by
  rw [Group.fg_iff]
  refine ⟨{horizontal p, horizontal q, middle, central p, central q}, top_unique ?_, by simp⟩
  intro x _
  apply generate
  all_goals apply Subgroup.subset_closure; simp

/-- The first two horizontal elements generate after extracting unique roots.
Their commutator has middle coordinate 12, so its commutators with the
horizontal elements give the 144th powers of the two central generators. -/
theorem generate_with_roots (H : Subgroup G)
    (hp : horizontal p ∈ H) (hq : horizontal q ∈ H)
    (hr : ∀ (n : ℕ), n ≠ 0 → ∀ x : G, x ^ n ∈ H → x ∈ H) (x : G) : x ∈ H := by
  let r := ⁅horizontal p, horizontal q⁆
  have hcomm {a b : G} (ha : a ∈ H) (hb : b ∈ H) : ⁅a,b⁆ ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  have hm : r ∈ H := hcomm hp hq
  have hv : r.v = 0 := v_comm _ _
  have ht : r.t = 12 := by norm_num [r, t_comm, D, horizontal, p, q]
  have hz (u : V) (hu : horizontal u ∈ H) : central u ∈ H := by
    apply hr 144 (by decide)
    have he : central u ^ (144 : ℕ) = ⁅horizontal u, r⁆ := by
      rw [pow_coord, comm_vertical _ _ hv, ht]
      ext <;> norm_num [central, horizontal]
    rw [he]
    exact hcomm hu hm
  have hzp := hz p hp
  have hzq := hz q hq
  apply generate H hp hq _ hzp hzq
  apply hr 12 (by decide)
  have he : middle ^ (12 : ℕ) = r * central (-r.z) := by
    rw [pow_coord]
    ext <;> simp [z_mul, middle, central, hv, ht, D]
  rw [he]
  exact H.mul_mem hm (central_span _ hzp hzq _)

theorem agree {X : Type} [Group X] [HasUniqueRoots X] (a b : G →* X)
    (hp : a (horizontal p) = b (horizontal p))
    (hq : a (horizontal q) = b (horizontal q)) (x : G) : a x = b x := by
  apply generate_with_roots (a.eqLocus b) hp hq _ x
  intro n hn y hy
  change a (y ^ n) = b (y ^ n) at hy
  rw [map_pow, map_pow] at hy
  exact pow_left_injective hn hy

/-!
Every automorphism induces an integral linear automorphism of the first coordinate.
The determinant-twisted lifts split this action.  Its kernel is parameterized by a
vector and two integral columns.
-/

abbrev M := V × V

def mat (m : M) : V →+ V where
  toFun u := u.1 • m.1 + u.2 • m.2
  map_zero' := by simp
  map_add' u v := by ext <;> simp <;> ring

lemma mat_apply (m : M) (u : V) : mat m u = u.1 • m.1 + u.2 • m.2 := rfl
@[simp] lemma mat_p (m : M) : mat m p = m.1 := by simp [mat_apply, p]
@[simp] lemma mat_q (m : M) : mat m q = m.2 := by simp [mat_apply, q]

def first : G →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' _ _ := rfl

def induced (g : MulAut G) : V →+ V :=
  mat ((g (horizontal p)).v, (g (horizontal q)).v)

/-- Agreement on the two horizontal elements already determines the first
coordinate, because the integral plane has unique roots. -/
theorem first_action (g : MulAut G) (x : G) : (g x).v = induced g x.v := by
  let a := first.comp g.toMonoidHom
  let b := (induced g).toMultiplicative.comp first
  have hp : a (horizontal p) = b (horizontal p) := by
    change (g (horizontal p)).v = induced g p
    rw [induced, mat_p]
  have hq : a (horizontal q) = b (horizontal q) := by
    change (g (horizontal q)).v = induced g q
    rw [induced, mat_q]
  exact agree a b hp hq x

def lin (g : MulAut G) : L where
  toFun := induced g
  invFun := induced g⁻¹
  left_inv u := by
    change induced g⁻¹ (induced g (horizontal u).v) = (horizontal u).v
    rw [← first_action, ← first_action]
    exact congrArg G.v (g.symm_apply_apply _)
  right_inv u := by
    change induced g (induced g⁻¹ (horizontal u).v) = (horizontal u).v
    rw [← first_action, ← first_action]
    exact congrArg G.v (g.apply_symm_apply _)
  map_add' := map_add (induced g)

theorem lin_apply (g : MulAut G) (x : G) : (g x).v = lin g x.v :=
  first_action g x

theorem lin_mul (g h : MulAut G) : lin (g*h) = lin g * lin h := by
  apply AddEquiv.ext
  intro u
  change lin (g*h) (horizontal u).v = lin g (lin h (horizontal u).v)
  rw [← lin_apply, ← lin_apply, ← lin_apply]
  rfl

def act (A : L) (x : G) : G :=
  ⟨A x.v, det A * x.t, det A • A x.z⟩

lemma act_mul (A : L) (x y : G) : act A (x*y) = act A x * act A y := by
  apply G.ext
  · simp [act]
  · simp [act, D_lin]
    ring
  · simp only [act, z_mul, map_add, map_sub, map_zsmul, D_lin]
    ext <;> simp <;> ring

lemma act_act (A B : L) (x : G) : act A (act B x) = act (A*B) x := by
  apply G.ext
  · rfl
  · simp [act, det_mul, mul_assoc]
  · simp only [act, map_zsmul, det_mul, mul_smul]
    rfl

@[simp] lemma act_one (x : G) : act 1 x = x := by ext <;> simp [act]

def lift (A : L) : MulAut G where
  toFun := act A
  invFun := act A⁻¹
  map_mul' := act_mul A
  left_inv x := by rw [act_act, inv_mul_cancel, act_one]
  right_inv x := by rw [act_act, mul_inv_cancel, act_one]

@[simp] theorem lin_lift (A : L) : lin (lift A) = A := by
  apply AddEquiv.ext
  intro u
  change lin (lift A) (horizontal u).v = A u
  rw [← lin_apply]
  rfl

theorem lin_inv (g : MulAut G) : lin g⁻¹ = (lin g)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← lin_mul, mul_inv_cancel]
  apply AddEquiv.ext
  intro u
  change lin 1 (horizontal u).v = u
  rw [← lin_apply]
  rfl

def N (g : MulAut G) : Prop := lin g = 1

lemma N.mul {x y : MulAut G} (hx : N x) (hy : N y) : N (x*y) := by
  unfold N at *
  rw [lin_mul, hx, hy, one_mul]

lemma N.inv {x : MulAut G} (hx : N x) : N x⁻¹ := by
  unfold N at *
  rw [lin_inv, hx, inv_one]

lemma N.conj (g : MulAut G) {x : MulAut G} (hx : N x) : N (g*x*g⁻¹) := by
  unfold N at *
  rw [lin_mul, lin_mul, hx, mul_one, lin_inv, mul_inv_cancel]

def shear (u : V) (m : M) (x : G) : G :=
  ⟨x.v, x.t + D u x.v, x.z + x.t • u + mat m x.v⟩

def unshear (u : V) (m : M) (x : G) : G :=
  ⟨x.v, x.t - D u x.v, x.z - (x.t - D u x.v) • u - mat m x.v⟩

def twist (u : V) (m : M) : MulAut G where
  toFun := shear u m
  invFun := unshear u m
  map_mul' x y := by
    ext <;> simp [shear, z_mul, D] <;> ring
  left_inv x := by ext <;> simp [shear, unshear] <;> ring
  right_inv x := by ext <;> simp [shear, unshear] <;> ring

def coef (g : MulAut G) : V :=
  ((g (horizontal q)).t, -(g (horizontal p)).t)

def cols (g : MulAut G) : M :=
  ((g (horizontal p)).z, (g (horizontal q)).z)

def C (x : MulAut G) : Prop := N x ∧ coef x = 0

theorem twist_mem (u : V) (m : M) : N (twist u m) := by
  unfold N
  apply AddEquiv.ext
  intro w
  change lin (twist u m) (horizontal w).v = w
  rw [← lin_apply]
  rfl

@[simp] theorem coef_twist (u : V) (m : M) : coef (twist u m) = u := by
  change ((shear u m (horizontal q)).t, -(shear u m (horizontal p)).t) = u
  ext <;> simp [shear, horizontal, D, p, q]

@[simp] theorem cols_twist (u : V) (m : M) : cols (twist u m) = m := by
  change ((shear u m (horizontal p)).z, (shear u m (horizontal q)).z) = m
  simp [shear, horizontal]

/-- The remaining three coordinates of the two images specify a unique twist. -/
theorem kernel_eq {x : MulAut G} (hx : N x) : x = twist (coef x) (cols x) := by
  apply MulEquiv.ext
  intro a
  apply agree x.toMonoidHom (twist (coef x) (cols x)).toMonoidHom _ _ a
  · change x (horizontal p) = shear (coef x) (cols x) (horizontal p)
    apply G.ext
    · rw [lin_apply, show lin x = 1 from hx]
      rfl
    · simp [shear, horizontal, coef, D, p]
    · simp [shear, horizontal, cols]
  · change x (horizontal q) = shear (coef x) (cols x) (horizontal q)
    apply G.ext
    · rw [lin_apply, show lin x = 1 from hx]
      rfl
    · simp [shear, horizontal, coef, D, q]
    · simp [shear, horizontal, cols]

theorem eval_N {x : MulAut G} (hx : N x) (a : G) : x a = shear (coef x) (cols x) a :=
  congrArg (fun g : MulAut G => g a) (kernel_eq hx)

theorem eval_C {x : MulAut G} (hx : C x) (a : G) :
    x a = ⟨a.v,a.t,a.z + mat (cols x) a.v⟩ := by
  rw [eval_N hx.1, hx.2]
  simp [shear, D]

def correction (u w : V) : M := ((-w.2) • u, w.1 • u)

theorem coef_mul {x y : MulAut G} (hx : N x) (hy : N y) :
    coef (x*y) = coef x + coef y := by
  change ((x (y (horizontal q))).t, -(x (y (horizontal p))).t) = _
  rw [eval_N hx, eval_N hx, eval_N hy, eval_N hy]
  ext <;> simp [shear, horizontal, D, p, q]
  ring

theorem cols_mul {x y : MulAut G} (hx : N x) (hy : N y) :
    cols (x*y) = cols x + cols y + correction (coef x) (coef y) := by
  change ((x (y (horizontal p))).z, (x (y (horizontal q))).z) = _
  rw [eval_N hx, eval_N hx, eval_N hy, eval_N hy]
  simp only [shear, horizontal, mat_p, mat_q]
  ext <;> simp [correction, D, p, q] <;> ring

theorem cols_mul_C {x y : MulAut G} (hx : C x) (hy : C y) :
    cols (x*y) = cols x + cols y := by
  rw [cols_mul hx.1 hy.1, hx.2]
  simp [correction]

theorem coef_conj_N {g x : MulAut G} (hg : N g) (hx : N x) :
    coef (g*x*g⁻¹) = coef x := by
  have h := coef_mul (N.conj g hx) hg
  rw [inv_mul_cancel_right, coef_mul hg hx, add_comm] at h
  exact (add_right_cancel h).symm

theorem commutes_C {g x : MulAut G} (hg : N g) (hx : C x) : g*x = x*g := by
  rw [kernel_eq (hg.mul hx.1), kernel_eq (hx.1.mul hg)]
  rw [coef_mul hg hx.1, coef_mul hx.1 hg, cols_mul hg hx.1, cols_mul hx.1 hg, hx.2]
  simp [correction, add_comm]

theorem split_conj (g x : MulAut G) :
    ∃ h, N h ∧ g*x*g⁻¹ = h * (lift (lin g)*x*(lift (lin g))⁻¹) * h⁻¹ := by
  refine ⟨g * (lift (lin g))⁻¹, ?_, ?_⟩
  · unfold N
    rw [lin_mul, lin_inv, lin_lift, mul_inv_cancel]
  · group

/-! Conjugation on the shear vectors and the integral matrix lattice. -/
theorem lift_conj_t (A : L) {x : MulAut G} (hx : N x) (u : V) :
    ((lift A*x*(lift A)⁻¹) (horizontal u)).t = D (A (coef x)) u := by
  change (act A (x (act A⁻¹ (horizontal u)))).t = _
  rw [eval_N hx]
  change det A * (det A⁻¹ * 0 + D (coef x) (A.symm u)) = _
  rw [mul_zero, zero_add, ← D_lin, A.apply_symm_apply]

theorem coef_lift_conj (A : L) {x : MulAut G} (hx : N x) :
    coef (lift A*x*(lift A)⁻¹) = A (coef x) := by
  change (((lift A*x*(lift A)⁻¹) (horizontal q)).t,
    -((lift A*x*(lift A)⁻¹) (horizontal p)).t) = _
  rw [lift_conj_t A hx, lift_conj_t A hx]
  ext <;> simp [D, p, q]

theorem coef_conj (g : MulAut G) {x : MulAut G} (hx : N x) :
    coef (g*x*g⁻¹) = lin g (coef x) := by
  obtain ⟨h, hh, he⟩ := split_conj g x
  rw [he, coef_conj_N hh (N.conj _ hx), coef_lift_conj _ hx]

theorem C.conj (g : MulAut G) {x : MulAut G} (hx : C x) : C (g*x*g⁻¹) :=
  ⟨N.conj g hx.1, by rw [coef_conj g hx.1, hx.2, map_zero]⟩

/-- Recover the adjugate action directly from the alternating form. -/
lemma adj (A : L) (w : V) : det A • A.symm w = (D w (A q), D (A p) w) := by
  have h := D_lin A (A.symm w) q
  have k := D_lin A p (A.symm w)
  rw [A.apply_symm_apply] at h k
  rw [h,k]
  ext <;> simp [D,p,q]

def adjConj (A : L) (m : M) (w : V) : V :=
  A (mat m (D w (A q), D (A p) w))

theorem lift_conj_z (A : L) {x : MulAut G} (hx : C x) (w : V) :
    ((lift A*x*(lift A)⁻¹) (horizontal w)).z = adjConj A (cols x) w := by
  change (act A (x (act A⁻¹ (horizontal w)))).z = _
  rw [eval_C hx]
  change det A • A (det A⁻¹ • A.symm 0 + mat (cols x) (A.symm w)) = _
  rw [map_zero, smul_zero, zero_add, ← map_zsmul, ← map_zsmul, adj]
  rfl

theorem cols_conj (g : MulAut G) {x : MulAut G} (hx : C x) :
    cols (g*x*g⁻¹) =
      (adjConj (lin g) (cols x) p, adjConj (lin g) (cols x) q) := by
  obtain ⟨h, hh, he⟩ := split_conj g x
  rw [he, commutes_C hh (C.conj _ hx), mul_inv_cancel_right]
  exact Prod.ext (lift_conj_z _ hx p) (lift_conj_z _ hx q)

/-- Matrix coordinates in the basis with scalar generator -I. -/
def encode (m : M) : E :=
  ((-(m.1.1 : ℚ) - m.2.2) / 2, (-(m.1.1 : ℚ) + m.2.2) / 2,
    -(m.2.1 : ℚ), -(m.1.2 : ℚ))

def zed (x : MulAut G) : E := encode (cols x)

lemma encode_add (m n : M) : encode (m+n) = encode m + encode n := by
  ext <;> simp [encode] <;> ring

lemma encode_inj : Function.Injective encode := by
  intro m n he
  have ha := congrArg Prod.fst he
  have hb := congrArg (fun v : E => v.2.1) he
  have hc := congrArg (fun v : E => v.2.2.1) he
  have hd := congrArg (fun v : E => v.2.2.2) he
  simp only [encode] at ha hb hc hd
  ext
  · have h : (m.1.1 : ℚ) = n.1.1 := by linarith
    exact_mod_cast h
  · simpa using hd
  · simpa using hc
  · have h : (m.2.2 : ℚ) = n.2.2 := by linarith
    exact_mod_cast h

theorem zed_mul {x y : MulAut G} (hx : C x) (hy : C y) :
    zed (x*y) = zed x + zed y := by
  unfold zed
  rw [cols_mul_C hx hy, encode_add]

theorem zed_inj {x y : MulAut G} (hx : C x) (hy : C y) (he : zed x = zed y) : x = y := by
  have hm : cols x = cols y := encode_inj he
  rw [kernel_eq hx.1, kernel_eq hy.1, hx.2, hy.2, hm]

theorem encode_adjConj (A : L) (m : M) :
    encode (adjConj A m p, adjConj A m q) = rho A false (encode m) := by
  unfold adjConj
  rw [lin_formula A (mat m (D p (A q), D (A p) p)),
      lin_formula A (mat m (D q (A q), D (A p) q))]
  ext <;> simp [encode, rho, mat_apply, det, D, p, q] <;> ring

theorem zed_conj (g : MulAut G) {x : MulAut G} (hx : C x) :
    zed (g*x*g⁻¹) = rho (lin g) false (zed x) := by
  unfold zed
  rw [cols_conj g hx, encode_adjConj]

/-! The integral lattice and commutator of the first automorphism group. -/

def scalar (a : ℤ) : M := ((-a, 0), (0, -a))

lemma encode_scalar (a : ℤ) : encode (scalar a) = (a : ℚ) • e := by
  ext <;> simp [scalar, encode, e]

lemma twist_zero (m : M) : C (twist 0 m) := ⟨twist_mem _ _, coef_twist _ _⟩

/-- Comparing both product orders leaves a scalar matrix. -/
theorem comm_eq {x y : MulAut G} (hx : N x) (hy : N y) :
    x*y*x⁻¹*y⁻¹ = twist 0 (scalar (D (coef x) (coef y))) := by
  let m := scalar (D (coef x) (coef y))
  have ht := twist_mem 0 m
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  rw [kernel_eq (hx.mul hy), kernel_eq ((ht.mul hy).mul hx)]
  congr 1
  · rw [coef_mul hx hy, coef_mul (ht.mul hy) hx, coef_mul ht hy, coef_twist, zero_add, add_comm]
  · rw [cols_mul hx hy, cols_mul (ht.mul hy) hx, cols_mul ht hy, coef_mul ht hy,
        coef_twist, cols_twist]
    ext <;> simp [m, scalar, correction, D] <;> ring

theorem zed_comm {x y : MulAut G} (hx : N x) (hy : N y) :
    zed (x*y*x⁻¹*y⁻¹) = ((1 : ℚ) * (D (coef x) (coef y) : ℚ)) • e := by
  rw [comm_eq hx hy, zed, cols_twist, encode_scalar, one_mul]

theorem axis (t : ℚ) : (∃ x, C x ∧ zed x = t • e) ↔ ∃ a : ℤ, t = a := by
  constructor
  · rintro ⟨x, _, he⟩
    refine ⟨-(cols x).1.1, ?_⟩
    have h := congrArg (fun u : E => u.1 + u.2.1) he
    simp [zed, encode, e] at h
    push_cast
    linarith
  · rintro ⟨a, rfl⟩
    exact ⟨twist 0 (scalar a), twist_zero _, by rw [zed, cols_twist, encode_scalar]⟩

lemma encode_bound (m : M) : Den 2 (encode m) := by
  refine ⟨-m.1.1 - m.2.2, -m.1.1 + m.2.2, -2 * m.2.1, -2 * m.1.2, ?_⟩
  ext <;> simp [encode, two_smul] <;> ring

lemma integral_encode (a b c d : ℤ) :
    encode ((-a-b,-d),(-c,-a+b)) = ((a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)) := by
  ext <;> simp [encode]
  ring

lemma clear_den (u : E) : ∃ n : ℕ, 0 < n ∧ Den n u := by
  rcases u with ⟨a,b,c,d⟩
  refine ⟨a.den*b.den*c.den*d.den, by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos) d.pos, ?_⟩
  refine ⟨a.num*b.den*c.den*d.den, b.num*a.den*c.den*d.den,
    c.num*a.den*b.den*d.den, d.num*a.den*b.den*c.den, ?_⟩
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> rw [nsmul_eq_mul]
  all_goals push_cast
  · rw [← Rat.mul_den_eq_num a]
    ring
  · rw [← Rat.mul_den_eq_num b]
    ring
  · rw [← Rat.mul_den_eq_num c]
    ring
  · rw [← Rat.mul_den_eq_num d]
    ring

theorem span (u : E) :
    ∃ (n : ℕ) (x : MulAut G), 0 < n ∧ C x ∧ zed x = n • u := by
  obtain ⟨n, hn, a,b,c,d,he⟩ := clear_den u
  refine ⟨n, twist 0 ((-a-b,-d),(-c,-a+b)), hn, twist_zero _, ?_⟩
  rw [zed, cols_twist, integral_encode, he]

/-- The first automorphism group has coefficient one and no sign factor. -/
def witness : Data (MulAut G) 1 where
  pos := by decide
  lin := lin
  neg := fun _ => false
  lin_mul := lin_mul
  neg_mul _ _ := rfl
  onto A := ⟨lift A, lin_lift _, rfl⟩
  N := N
  n_iff _ := by simp [N]
  v := coef
  v_mul := coef_mul
  v_onto u := ⟨twist u 0, twist_mem _ _, coef_twist _ _⟩
  v_conj := coef_conj
  C := C
  c_iff _ := Iff.rfl
  z := zed
  z_mul := zed_mul
  z_inj := zed_inj
  z_conj := zed_conj
  span := span
  bound := ⟨2, by decide, fun x _ => encode_bound (cols x)⟩
  axis := axis
  comm := by
    intro x y hx hy
    simpa using zed_comm hx hy

end Seed

theorem seed : ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsMulTorsionFree G ∧
    Group.IsNilpotent G ∧ Nonempty (Data (MulAut G) 1) :=
  ⟨Seed.G, inferInstance, Seed.finite_generation, inferInstance, Seed.nilpotent, ⟨Seed.witness⟩⟩

end K49

#print axioms K49.seed

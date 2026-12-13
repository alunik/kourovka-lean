import K629.Core

noncomputable section
set_option autoImplicit false

namespace K629.ClassTwo
universe u
variable {H : Type u} [Group H] (f : MulAut H ≃* A)
  (h : ∀ x : H, (piH f x).b = 1)
  (sur : ∀ v : V, ∃ x, piH f x = tr v)

abbrev q (x : H) : V := (piH f x).v

include h in
theorem ptr (x : H) : piH f x = tr (q f x) :=
  A.ext rfl (h x)

include h in
theorem qmul (x y : H) : q f (x * y) = q f x + q f y := by
  simp [q,h]

include h in
theorem qinv (x : H) : q f (x⁻¹) = -q f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← qmul f h]
  simp [q]

include h in
theorem qpow (x : H) (n : ℕ) : q f (x ^ n) = n • q f x := by
  induction n with
  | zero => simp [q]
  | succ n ih => rw [pow_succ, qmul f h, ih, add_smul, one_smul]

include h in
theorem qact (b : B) (x : H) : q f (f.symm (linA b) x) = b.val (q f x) := by
  unfold q
  rw [pnatur, f.apply_symm_apply, ptr f h x, conj_tr]
  rfl

include h in
theorem cen7 (x : H) : piH f (x ^ 7) = 1 := by
  rw [ptr f h, qpow f h]
  have z : (7:ℕ) • q f x = 0 := by
    rw [nsmul_eq_mul, show ((7 : ℕ) : V) = 0 by decide, zero_mul]
  rw [z,tr_zero]

theorem cent {z : H} (hz : piH f z = 1) (y : H) : y * z = z * y :=
  Subgroup.mem_center_iff.mp ((pker f z).mp hz) y

/- In a group with central seventh powers and all commutators central,
the seventh-power function is multiplicative. -/
include h in
theorem pow7 (x y : H) : (x*y)^7 = x^7 * y^7 := by
  let c := y*x*(x*y)⁻¹
  have hc : piH f c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv, mul_inv_eq_one, ptr f h (y*x), ptr f h (x*y),
        qmul f h, qmul f h, add_comm]
  have swap : y*x = c*(x*y) := by unfold c; rw [inv_mul_cancel_right]
  have slide (n : ℕ) : y * x^n = c^n * (x^n * y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        y * x^(n+1) = y * x^n * x := by rw [pow_succ, mul_assoc]
        _ = c^n * (x^n * (y*x)) := by rw [ih]; simp only [mul_assoc]
        _ = c^n * ((x^n * c) * (x*y)) := by rw [swap, mul_assoc (x^n)]
        _ = c^(n+1) * (x^(n+1) * y) := by
          rw [cent f hc (x^n), pow_succ, pow_succ]; simp only [mul_assoc]
  have hc7 : c^7 = 1 := by
    have g := slide 7
    rw [cent f (cen7 f h x) y] at g
    exact mul_right_cancel (g.symm.trans (one_mul _).symm)
  have slide' (n : ℕ) (w : H) : w * c^n = c^n * w :=
    cent f (by rw [map_pow, hc, one_pow]) w
  have form (n : ℕ) : (x*y)^n = c^(n.choose 2) * (x^n * y^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (x*y)^(n+1) = (x*y) * (c^(n.choose 2) * (x^n * y^n)) := by
          rw [pow_succ', ih]
        _ = c^(n.choose 2) * (x * ((y * x^n) * y^n)) := by
          rw [← mul_assoc, slide']; simp only [mul_assoc]
        _ = c^(n.choose 2) * ((x * c^n) * (x^n * y) * y^n) := by
          rw [slide]; simp only [mul_assoc]
        _ = c^((n+1).choose 2) * (x^(n+1) * y^(n+1)) := by
          rw [slide', Nat.choose_succ_succ, Nat.choose_one_right, add_comm n, pow_add,
            pow_succ' x, pow_succ' y]
          simp only [mul_assoc]
  have g := form 7
  change (x*y)^7 = c^(7*3) * (x^7 * y^7) at g
  simpa only [pow_mul, hc7, one_pow, one_mul] using g

/-- A square-zero central correction defines an automorphism. -/
theorem correction (p : H →* H) (pc : ∀ x, piH f (p x) = 1)
    (pp : ∀ x, p (p x) = 1) :
    ∃ a : MulAut H, (∀ x, a x = x * p x) ∧ (∀ x, a⁻¹ x = x * (p x)⁻¹) ∧
      ∀ x, piH f (a x) = piH f x := by
  let a : MulAut H :=
    { toFun := fun x => x * p x
      invFun := fun x => x * (p x)⁻¹
      left_inv := by intro x; simp [map_mul, pp]
      right_inv := by intro x; simp [map_mul, pp]
      map_mul' := by
        intro x y
        rw [map_mul, mul_assoc x y, ← mul_assoc y, cent f (pc x) y]
        simp only [mul_assoc] }
  refine ⟨a, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x
  change piH f (x * p x) = piH f x
  rw [map_mul, pc, mul_one]

include sur in
theorem correction_tr (a : MulAut H) (ha : ∀ x, piH f (a x) = piH f x) :
    f a = tr (f a).v := by
  obtain ⟨z,hz,hv⟩ := pfix_inner f sur a ha
  rw [hz] at hv ⊢
  exact hv

/- An arbitrary central element of exponent seven can be detected by an
inner correction. Conjugating this correction by the negative identity
inverts it, so the element itself is fixed. -/
include h sur in
theorem fix7 (z : H) (hz : piH f z = 1) (hz7 : z^7 = 1) :
    f.symm (linA negB) z = z := by
  have hpmod (n : ℕ) : z^(n % 7) = z^n := by
    calc
      _ = z^(n % 7) * (z^7)^(n / 7) := by rw [hz7, one_pow, mul_one]
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  let p : H →* H := MonoidHom.mk' (fun x => z ^ (q f x).1.val) (by
    intro x y
    rw [qmul f h, Prod.fst_add, ZMod.val_add, hpmod, pow_add])
  have pc (x : H) : piH f (p x) = 1 := by
    change piH f (z ^ _) = 1
    rw [map_pow, hz, one_pow]
  have pp (x : H) : p (p x) = 1 := by
    change z ^ (q f (p x)).1.val = 1
    simp [q,pc]
  obtain ⟨a, ha, hai, haf⟩ := correction f p pc pp
  let d := f.symm (linA negB)
  have hd : f d = linA negB := f.apply_symm_apply _
  have eq : d * a = a⁻¹ * d := by
    apply f.injective
    rw [map_mul, map_mul, map_inv, hd, correction_tr f sur a haf,
      ← mul_inv_eq_iff_eq_mul, conj_tr, linA_b, negB_apply, tr_neg]
  obtain ⟨x,hx⟩ := sur e1
  have px : p x = z := by
    change z ^ (q f x).1.val = z
    rw [show q f x = e1 from congrArg A.v hx]
    change z ^ 1 = z
    rw [pow_one]
  have qdx : q f (d x) = -e1 := by
    change q f (f.symm (linA negB) x) = _
    rw [qact f h, negB_apply]
    simp [q,hx]
  have pdx : p (d x) = z⁻¹ := by
    have p1 : p (d x * x) = 1 := by
      change z ^ (q f (d x * x)).1.val = 1
      rw [qmul f h, qdx, show q f x = e1 from congrArg A.v hx]
      simp
    rw [map_mul, px] at p1
    exact eq_inv_of_mul_eq_one_left p1
  have hh := DFunLike.congr_fun eq x
  change d (a x) = a⁻¹ (d x) at hh
  rw [ha, map_mul, px, hai, pdx, inv_inv] at hh
  exact mul_left_cancel hh

end K629.ClassTwo

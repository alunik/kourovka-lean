import K49.Basic

/-! Generation of the additive automorphisms of the integral plane, by row reduction. -/

noncomputable section
namespace K49.Cocycle
abbrev Plane := V
abbrev Act := L

def rot : Act where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring

def turn : Act where
  toFun v := (-v.2, v.1 + v.2)
  invFun v := (v.2 + v.1, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp <;> ring

def swap : Act where
  toFun v := (v.2, v.1)
  invFun v := (v.2, v.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def upper (a : ℤ) : Act where
  toFun v := (v.1 + a*v.2, v.2)
  invFun v := (v.1 - a*v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring

@[simp] theorem rot_app (v : Plane) : rot v = (-v.2,v.1) := rfl
@[simp] theorem turn_app (v : Plane) : turn v = (-v.2,v.1+v.2) := rfl
@[simp] theorem swap_app (v : Plane) : swap v = (v.2,v.1) := rfl
@[simp] theorem upper_app (a : ℤ) (v : Plane) : upper a v = (v.1+a*v.2,v.2) := rfl

theorem act_apply (A : Act) (v : Plane) :
    A v = (v.1 * (A (1,0)).1 + v.2 * (A (0,1)).1,
           v.1 * (A (1,0)).2 + v.2 * (A (0,1)).2) := by
  have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
    ext <;> simp
  calc
    A v = A (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) := congrArg A hv
    _ = _ := by rw [map_add, map_zsmul, map_zsmul]; ext <;> simp [zsmul_eq_mul]

theorem upper_mul (i j : ℤ) : upper (i+j) = upper i * upper j := by
  ext v <;> simp; ring

theorem upper_all (P : Act → Prop) (one : P 1)
    (mul : ∀ A B, P A → P B → P (A*B))
    (inv : ∀ A, P A → P A⁻¹) (r : P rot) (t : P turn) (i : ℤ) :
    P (upper i) := by
  have h : upper 1 = rot⁻¹ * turn := by
    apply AddEquiv.ext
    intro v
    change (v.1 + 1 * v.2, v.2) = (v.1 + v.2, - -v.2)
    simp
  have hh : P (upper 1) := by rw [h]; exact mul _ _ (inv _ r) t
  have hneg : upper (-1) = (upper 1)⁻¹ := by
    apply AddEquiv.ext
    intro v
    change (v.1 + (-1)*v.2,v.2) = (v.1 - 1*v.2,v.2)
    simp [sub_eq_add_neg]
  induction i using Int.induction_on with
  | zero =>
    have h0 : upper 0 = 1 := by ext <;> simp
    rwa [h0]
  | succ n ih =>
    rw [upper_mul]
    exact mul _ _ ih hh
  | pred n ih =>
    rw [sub_eq_add_neg, upper_mul, hneg]
    exact mul _ _ ih (inv _ hh)

theorem triangular (P : Act → Prop) (one : P 1)
    (mul : ∀ A B, P A → P B → P (A*B))
    (inv : ∀ A, P A → P A⁻¹)
    (r : P rot) (t : P turn) (j : P swap)
    (A : Act) (h : (A (1,0)).2 = 0) : P A := by
  obtain ⟨w, hw⟩ := A.surjective (0,1)
  rw [act_apply A w] at hw
  have dw : w.2 * (A (0,1)).2 = 1 := by simpa [h] using congrArg Prod.snd hw
  have ds := Int.isUnit_iff.mp (show IsUnit (A (0,1)).2 from
    ⟨⟨(A (0,1)).2,w.2,by rw [mul_comm]; exact dw,dw⟩, rfl⟩)
  obtain ⟨u, hu⟩ := A.surjective (1,0)
  rw [act_apply A u] at hu
  have u2 : u.2 * (A (0,1)).2 = 0 := by simpa [h] using congrArg Prod.snd hu
  have uz : u.2 = 0 := (mul_eq_zero.mp u2).resolve_right (by omega)
  have aw : u.1 * (A (1,0)).1 = 1 := by simpa [uz] using congrArg Prod.fst hu
  have asg := Int.isUnit_iff.mp (show IsUnit (A (1,0)).1 from
    ⟨⟨(A (1,0)).1,u.1,by rw [mul_comm]; exact aw,aw⟩, rfl⟩)
  have hU := upper_all P one mul inv r t
  rcases asg with a|a <;> rcases ds with d|d
  · have e : A = upper (A (0,1)).1 := by
      apply AddEquiv.ext
      intro v
      rw [act_apply A v]
      simp [a,d,h]; ring
    rw [e]
    exact hU _
  · have e : A = (swap * rot) * upper (A (0,1)).1 := by
      apply AddEquiv.ext
      intro v
      rw [act_apply A v]
      simp [a,d,h]; ring
    rw [e]
    exact mul _ _ (mul _ _ j r) (hU _)
  · have e : A = (rot * swap) * upper (-(A (0,1)).1) := by
      apply AddEquiv.ext
      intro v
      rw [act_apply A v]
      simp [a,d,h]; ring
    rw [e]
    exact mul _ _ (mul _ _ r j) (hU _)
  · have e : A = (rot * rot) * upper (-(A (0,1)).1) := by
      apply AddEquiv.ext
      intro v
      rw [act_apply A v]
      simp [a,d,h]; ring
    rw [e]
    exact mul _ _ (mul _ _ r r) (hU _)

theorem generate (P : Act → Prop) (one : P 1)
    (mul : ∀ A B, P A → P B → P (A*B))
    (inv : ∀ A, P A → P A⁻¹) (r : P rot) (t : P turn) (j : P swap)
    (A : Act) : P A := by
  generalize hn : (A (1,0)).2.natAbs = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases h : (A (1,0)).2 = 0
    · exact triangular P one mul inv r t j A h
    let a := (A (1,0)).1
    let b := (A (1,0)).2
    let U := swap * upper (-(a / b))
    have hU : P U := mul _ _ j (upper_all P one mul inv r t _)
    have hsmall : ((U*A) (1,0)).2.natAbs < n := by
      have hc : ((U*A) (1,0)).2 = a % b := by
        change a + -(a / b) * b = a % b
        rw [Int.emod_def]
        ring
      rw [hc, ← hn]
      change (a % b).natAbs < b.natAbs
      have h1 := Int.emod_lt a (show b ≠ 0 from h)
      have h2 := Int.emod_nonneg a (show b ≠ 0 from h)
      omega
    have hA := mul _ _ (inv _ hU) (ih _ hsmall (U*A) rfl)
    simpa only [inv_mul_cancel_left] using hA

end K49.Cocycle

import K1845.Defs

/-! Coordinate calculations on lower central factors. -/
noncomputable section
namespace K1845.Coord
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {p i j k : ℕ} {A B C : Subgroup G}

theorem zero_of_next (d : Coord G p k) {x : G} (hx : x ∈ L G (k+1)) :
    d.val x = 0 :=
  (d.ker (antiL (Nat.le_succ k) hx)).mpr hx

@[simp] theorem one (d : Coord G p k) : d.val 1 = 0 :=
  d.zero_of_next (one_mem _)

theorem inv (d : Coord G p k) {x : G} (hx : x ∈ L G k) :
    d.val x⁻¹ = - d.val x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← d.mul ((L G k).inv_mem hx) hx, inv_mul_cancel, d.one]

theorem pow (d : Coord G p k) {x : G} (hx : x ∈ L G k) (n : ℕ) :
    d.val (x^n) = n * d.val x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, d.mul ((L G k).pow_mem hx n) hx, ih,
      Nat.cast_succ, add_mul, one_mul]

theorem conj (d : Coord G p k) (hk : 1 ≤ k) (g : G) {x : G} (hx : x ∈ L G k) :
    d.val (g*x*g⁻¹) = d.val x := by
  have hc : ⁅g,x⁆ ∈ L G (k+1) := by
    rw [L_step hk, commutator_comm]
    exact commutator_mem_commutator (mem_top g) hx
  have e : g*x*g⁻¹ = ⁅g,x⁆ * x := by simp [commutatorElement_def]
  rw [e, d.mul (antiL (Nat.le_succ k) hc) hx, d.zero_of_next hc, zero_add]

theorem switch (d : Coord G p k) (_hk : 1 ≤ k) (hb : ⁅A,B⁆ ≤ L G k)
    {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    d.val ⁅y,x⁆ = -d.val ⁅x,y⁆ := by
  rw [← commutatorElement_inv, d.inv (hb (commutator_mem_commutator hx hy))]

theorem comm_left_mul (d : Coord G p k) (hk : 1 ≤ k) (hb : ⁅A,B⁆ ≤ L G k)
    {x x' y : G} (hx : x ∈ A) (hx' : x' ∈ A) (hy : y ∈ B) :
    d.val ⁅x*x',y⁆ = d.val ⁅x,y⁆ + d.val ⁅x',y⁆ := by
  have h := hb (commutator_mem_commutator hx hy)
  have h' := hb (commutator_mem_commutator hx' hy)
  rw [commutatorElement_mul_left_eq_conj_mul,
    d.mul ((instNormalL k).conj_mem _ h' x) h, d.conj hk x h', add_comm]

theorem comm_right_mul (d : Coord G p k) (hk : 1 ≤ k) (hb : ⁅A,B⁆ ≤ L G k)
    {x y y' : G} (hx : x ∈ A) (hy : y ∈ B) (hy' : y' ∈ B) :
    d.val ⁅x,y*y'⁆ = d.val ⁅x,y⁆ + d.val ⁅x,y'⁆ := by
  have h := hb (commutator_mem_commutator hx hy)
  have h' := hb (commutator_mem_commutator hx hy')
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc,
    ← mul_assoc y, d.mul h ((instNormalL k).conj_mem _ h' y), d.conj hk y h']

/-- Any additive function on a layer which vanishes one step deeper is
determined by its value at an element with coordinate one. -/
theorem linear [NeZero p] (d : Coord G p k) (f : G → ZMod p)
    (hm : ∀ {x y : G}, x ∈ L G k → y ∈ L G k → f (x*y) = f x + f y)
    (hz : ∀ {x : G}, x ∈ L G (k+1) → f x = 0)
    {x a : G} (hx : x ∈ L G k) (ha : a ∈ L G k) (ua : d.val a = 1) :
    f x = d.val x * f a := by
  have fp (n : ℕ) : f (a^n) = n * f a := by
    induction n with
    | zero => rw [pow_zero, hz (one_mem _), Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, hm ((L G k).pow_mem ha n) ha, ih,
        Nat.cast_succ, add_mul, one_mul]
  let n := (d.val x).val
  have hn : (n : ZMod p) = d.val x := ZMod.natCast_zmod_val _
  have hp := (L G k).pow_mem ha n
  have hi := (L G k).inv_mem hp
  have hr := (L G k).mul_mem hx hi
  have hr' : x * (a^n)⁻¹ ∈ L G (k+1) := by
    apply (d.ker hr).mp
    rw [d.mul hx hi, d.inv hp, d.pow ha, ua, mul_one, hn, add_neg_cancel]
  calc
    f x = f (x*(a^n)⁻¹*a^n) := by rw [inv_mul_cancel_right]
    _ = d.val x * f a := by rw [hm hr hp, hz hr', zero_add, fp, hn]

theorem propRight [NeZero p] (d : Coord G p k) (v : Coord G p j)
    (hk : 1 ≤ k) (hb : ⁅A,L G j⁆ ≤ L G k)
    (hj : ⁅A,L G (j+1)⁆ ≤ L G (k+1))
    {x y b : G} (hx : x ∈ A) (hy : y ∈ L G j) (hb' : b ∈ L G j) (vb : v.val b = 1) :
    d.val ⁅x,y⁆ = v.val y * d.val ⁅x,b⁆ :=
  v.linear (fun z => d.val ⁅x,z⁆)
    (fun h h' => d.comm_right_mul hk hb hx h h')
    (fun h => d.zero_of_next (hj (commutator_mem_commutator hx h))) hy hb' vb

theorem propLeft [NeZero p] (d : Coord G p k) (u : Coord G p i)
    (hk : 1 ≤ k) (hb : ⁅L G i,B⁆ ≤ L G k)
    (hi : ⁅L G (i+1),B⁆ ≤ L G (k+1))
    {x y a : G} (hx : x ∈ L G i) (hy : y ∈ B) (ha : a ∈ L G i) (ua : u.val a = 1) :
    d.val ⁅x,y⁆ = u.val x * d.val ⁅a,y⁆ :=
  u.linear (fun z => d.val ⁅z,y⁆)
    (fun h h' => d.comm_left_mul hk hb h h' hy)
    (fun h => d.zero_of_next (hi (commutator_mem_commutator h hy))) hx ha ua

theorem comm_formula [NeZero p] (d : Coord G p k) (u : Coord G p i) (v : Coord G p j)
    (hk : 1 ≤ k) (hb : ⁅L G i, L G j⁆ ≤ L G k)
    (hi : ⁅L G (i+1), L G j⁆ ≤ L G (k+1)) (hj : ⁅L G i, L G (j+1)⁆ ≤ L G (k+1))
    {x y a b : G} (hx : x ∈ L G i) (hy : y ∈ L G j) (ha : a ∈ L G i) (hb' : b ∈ L G j)
    (ua : u.val a = 1) (vb : v.val b = 1) :
    d.val ⁅x,y⁆ = u.val x * v.val y * d.val ⁅a,b⁆ := by
  rw [d.propLeft u hk hb hi hx hy ha ua, d.propRight v hk hb hj ha hy hb' vb, mul_assoc]

end K1845.Coord

namespace K1845.Coord
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {p k : ℕ} {A B C : Subgroup G}

/-- Hall–Witt in a central factor. This version allows arbitrary subgroups
and keeps the inverses in the inner commutators. -/
theorem jacobi_inv (d : Coord G p k) (hk : 1 ≤ k)
    (ha : ⁅A,⁅B,C⁆⁆ ≤ L G k) (hb : ⁅B,⁅C,A⁆⁆ ≤ L G k) (hc : ⁅C,⁅A,B⁆⁆ ≤ L G k)
    {x y z : G} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) :
    d.val ⁅x,⁅y⁻¹,z⁆⁆ + d.val ⁅y,⁅z⁻¹,x⁆⁆ + d.val ⁅z,⁅x⁻¹,y⁆⁆ = 0 := by
  have hu := ha (commutator_mem_commutator hx (commutator_mem_commutator (B.inv_mem hy) hz))
  have hv := hb (commutator_mem_commutator hy (commutator_mem_commutator (C.inv_mem hz) hx))
  have hw := hc (commutator_mem_commutator hz (commutator_mem_commutator (A.inv_mem hx) hy))
  have u := (instNormalL k).conj_mem _ hu y
  have v := (instNormalL k).conj_mem _ hv z
  have w := (instNormalL k).conj_mem _ hw x
  have e : y * ⁅x,⁅y⁻¹,z⁆⁆ * y⁻¹ * (z * ⁅y,⁅z⁻¹,x⁆⁆ * z⁻¹) *
      (x * ⁅z,⁅x⁻¹,y⁆⁆ * x⁻¹) = 1 := by
    simpa only [mul_assoc] using conj_commutatorElement_right_commutatorElement_mul x y z
  have h := congrArg d.val e
  rw [d.mul ((L G k).mul_mem u v) w, d.mul u v, d.conj hk y hu,
    d.conj hk z hv, d.conj hk x hw, d.one] at h
  exact h

private theorem inner_inv (d : Coord G p k) (hk : 1 ≤ k)
    (ha : ⁅A,⁅B,C⁆⁆ ≤ L G k) (he : ⁅⁅B,A⁆,⁅B,C⁆⁆ ≤ L G (k+1))
    {x y z : G} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) :
    d.val ⁅x,⁅y⁻¹,z⁆⁆ = -d.val ⁅x,⁅y,z⁆⁆ := by
  have hu := ha (commutator_mem_commutator hx (commutator_mem_commutator (B.inv_mem hy) hz))
  have hyz := commutator_mem_commutator hy hz
  have hzy : ⁅z,y⁆ ∈ ⁅B,C⁆ := by
    rw [← commutatorElement_inv]
    exact inv_mem hyz
  have hv := ha (commutator_mem_commutator hx hzy)
  have hw := he (commutator_mem_commutator (commutator_mem_commutator hy hx) hzy)
  have step : y * ⁅x,⁅y⁻¹,z⁆⁆ * y⁻¹ = ⁅⁅y,x⁆ * x, ⁅z,y⁆⁆ := by
    rw [conjugate_commutatorElement]
    simp [commutatorElement_def, mul_assoc]
  rw [← d.conj hk y hu, step, commutatorElement_mul_left_eq_conj_mul,
    d.mul ((instNormalL k).conj_mem _ hv ⁅y,x⁆) (antiL (Nat.le_succ k) hw),
    d.conj hk _ hv, d.zero_of_next hw, add_zero]
  apply eq_neg_of_add_eq_zero_left
  rw [← d.comm_right_mul hk ha hx hzy hyz, ← commutatorElement_inv y z, inv_mul_cancel,
    commutatorElement_one_right, d.one]

/-- Ordinary Jacobi in a layer when the indicated fourfold errors vanish. -/
theorem jacobi (d : Coord G p k) (hk : 1 ≤ k)
    (ha : ⁅A,⁅B,C⁆⁆ ≤ L G k) (hb : ⁅B,⁅C,A⁆⁆ ≤ L G k) (hc : ⁅C,⁅A,B⁆⁆ ≤ L G k)
    (ea : ⁅⁅B,A⁆,⁅B,C⁆⁆ ≤ L G (k+1))
    (eb : ⁅⁅C,B⁆,⁅C,A⁆⁆ ≤ L G (k+1))
    (ec : ⁅⁅A,C⁆,⁅A,B⁆⁆ ≤ L G (k+1))
    {x y z : G} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) :
    d.val ⁅x,⁅y,z⁆⁆ + d.val ⁅y,⁅z,x⁆⁆ + d.val ⁅z,⁅x,y⁆⁆ = 0 := by
  have h := d.jacobi_inv hk ha hb hc hx hy hz
  rw [d.inner_inv hk ha ea hx hy hz, d.inner_inv hk hb eb hy hz hx,
    d.inner_inv hk hc ec hz hx hy, ← neg_add, ← neg_add, neg_eq_zero] at h
  exact h

end K1845.Coord

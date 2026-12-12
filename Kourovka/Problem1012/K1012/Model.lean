import K1012.Base

/-!
A concrete tower on a mixed-radix address and one bit. The schedule repeats
each pair cofinally. We write the functional as x + u(x+y), which is
congruent to uy - vx modulo u+v+1 and also gives the zero-pair convention.
-/
noncomputable section
namespace K1012
namespace Mixed

def atLevel (i : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair i).1

@[simp] theorem at_pair (x y i : ℕ) :
    atLevel (Nat.pair (Nat.pair x y) i) = (x,y) := by
  simp [atLevel]

def shift : ℕ → ℕ
  | 0 => 0
  | i+1 => (atLevel i).1 + (atLevel i).2 - 1

abbrev Digit (i : ℕ) := Dig shift i

def omegaAt (i : ℕ) (x y : ℤ) : Digit (i+1) :=
  (x : Digit (i+1)) + ((atLevel i).1 : Digit (i+1)) * ((x : Digit (i+1)) + (y : Digit (i+1)))

@[simp] theorem omega_zero (i : ℕ) : omegaAt i 0 0 = 0 := by simp [omegaAt]

@[simp] theorem omega_good (i : ℕ) : omegaAt i 1 (-1) = 1 := by simp [omegaAt]

theorem omega_add (i : ℕ) (x y a b : ℤ) :
    omegaAt i (x+a) (y+b) = omegaAt i x y + omegaAt i a b := by
  simp only [omegaAt, Int.cast_add]
  ring

theorem omega_hit (i x y : ℕ) : ∃ j ≥ i, omegaAt j x y = 0 := by
  let j := Nat.pair (Nat.pair x y) i
  refine ⟨j, Nat.right_le_pair _ _, ?_⟩
  have hp : atLevel j = (x,y) := at_pair x y i
  unfold omegaAt
  rw [hp]
  simp only [Int.cast_natCast]
  by_cases hx : x = 0
  · simp [hx]
  have hs : x+y+1 = shift (j+1) + 2 := by
    rw [shift, hp]
    dsimp
    omega
  have hmod : (x : Digit (j+1)) + y + 1 = 0 := by
    have h := ZMod.natCast_self (shift (j+1)+2)
    rw [← Nat.cast_add, ← (Nat.cast_one : ((1 : ℕ) : Digit (j+1)) = 1), ← Nat.cast_add, hs]
    exact h
  change (x : Digit (j+1)) + x * ((x : Digit (j+1)) + y) = 0
  calc
    _ = x * ((x : Digit (j+1)) + y + 1) := by ring
    _ = 0 := by rw [hmod, mul_zero]

theorem reset (i : ℕ) : ∃ j ≥ i, shift j = 0 := by
  refine ⟨Nat.pair (Nat.pair 0 0) i + 1, (Nat.right_le_pair _ _).trans (Nat.le_succ _), ?_⟩
  simp [shift]

def pack (i : ℕ) : (Digit i × X) ≃ X where
  toFun p := (p.1.val + (shift i + 2) * p.2.1, p.2.2)
  invFun z := (z.1, z.1 / (shift i + 2), z.2)
  left_inv := by
    rintro ⟨a,n,b⟩
    change ((↑(a.val + (shift i + 2) * n) : Digit i),
      (a.val + (shift i + 2) * n) / (shift i + 2), b) = (a,n,b)
    have hz : (↑(shift i + 2) : Digit i) = 0 := ZMod.natCast_self _
    rw [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero, ZMod.natCast_zmod_val,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
  right_inv := by
    rintro ⟨n,b⟩
    change ((n : Digit i).val + (shift i + 2) * (n / (shift i + 2)), b) = (n,b)
    rw [ZMod.val_natCast, Nat.mod_add_div]

@[simp] theorem pack_home (i : ℕ) (b : Bit) : pack i (0,(0,b)) = (0,b) := by
  simp [pack]

theorem pack_zero (i : ℕ) (j : Digit i) (z : X) :
    (pack i (j,z)).1 = 0 ↔ j = 0 ∧ z.1 = 0 := by
  change j.val + (shift i + 2) * z.1 = 0 ↔ _
  simp [ZMod.val_eq_zero]

def rotate (i : ℕ) (a : Digit i) : Perm :=
  ((pack i).symm.trans ((Equiv.addRight a).prodCongr (Equiv.refl X))).trans (pack i)

@[simp] theorem rotate_pack (i : ℕ) (a j : Digit i) (z : X) :
    rotate i a (pack i (j,z)) = pack i (j+a,z) := by
  simp [rotate]

@[simp] theorem rotate_zero (i : ℕ) : rotate i 0 = 1 := by
  apply Equiv.ext
  intro z
  obtain ⟨⟨j,w⟩,rfl⟩ := (pack i).surjective z
  simp

theorem rotate_add (i : ℕ) (a b : Digit i) :
    rotate i (a+b) = rotate i a * rotate i b := by
  apply Equiv.ext
  intro z
  obtain ⟨⟨j,w⟩,rfl⟩ := (pack i).surjective z
  simp [add_assoc, add_comm a b]

/-- On positive addresses, removing the initial digit reduces the address. -/
theorem tail_lt (i : ℕ) (z : X) (hz : z.1 ≠ 0) :
    ((pack i).symm z).2.1 < z.1 := by
  change z.1 / (shift i + 2) < z.1
  exact Nat.div_lt_self (by omega) (by omega)

/-- Recur through an initial string of zeros. When the address is zero
itself, only the lamp changes. -/
def act (i : ℕ) (x y : ℤ) (e : Bit) (z : X) : X :=
  if _h : z.1 = 0 then (0,z.2+e)
  else
    let p := (pack i).symm z
    pack i (p.1, if p.1 = 0 then act (i+1) x y e p.2
                 else if p.1 = 1 then rotate (i+1) (omegaAt i x y) p.2
                 else p.2)
termination_by z.1
decreasing_by exact tail_lt i z _h

@[simp] theorem act_home (i : ℕ) (x y : ℤ) (e b : Bit) :
    act i x y e (0,b) = (0,b+e) := by
  rw [act]
  simp

theorem act_pack (i : ℕ) (x y : ℤ) (e : Bit) (j : Digit i) (z : X) :
    act i x y e (pack i (j,z)) =
      pack i (j, if j = 0 then act (i+1) x y e z else
                 if j = 1 then rotate (i+1) (omegaAt i x y) z else z) := by
  by_cases h : (pack i (j,z)).1 = 0
  · obtain ⟨hj,hz⟩ := (pack_zero i j z).mp h
    obtain ⟨n,b⟩ := z
    change n = 0 at hz
    subst n
    subst j
    simp
  · rw [act, dite_eq_right h]
    simp only [Equiv.symm_apply_apply]

/-- Induction on the address, allowing the level to change with each digit. -/
theorem address_ind {P : ℕ → X → Prop} (home : ∀ i b, P i (0,b))
    (next : ∀ i (j : Digit i) z, (pack i (j,z)).1 ≠ 0 →
      P (i+1) z → P i (pack i (j,z))) (i : ℕ) (z : X) : P i z := by
  by_cases h : z.1 = 0
  · obtain ⟨n,b⟩ := z
    change n = 0 at h
    subst n
    exact home i b
  let p := (pack i).symm z
  have hp : pack i (p.1,p.2) = z := (pack i).apply_symm_apply z
  have hn : (pack i (p.1,p.2)).1 ≠ 0 := by rw [hp]; exact h
  have ih := address_ind (P := P) home next (i+1) p.2
  rw [← hp]
  exact next i p.1 p.2 hn ih
termination_by z.1
decreasing_by exact tail_lt i z h

theorem act_add (i : ℕ) (x y : ℤ) (e : Bit) (a b : ℤ) (f : Bit) (z : X) :
    act i (x+a) (y+b) (e+f) z = act i x y e (act i a b f z) := by
  induction i,z using address_ind with
  | home i c => simp [add_assoc, add_comm e f]
  | next i j z _ ih =>
    simp only [act_pack, omega_add, rotate_add, Equiv.Perm.mul_apply]
    split_ifs <;> simp [ih]

theorem act_lamp (i : ℕ) (e : Bit) (z : X) :
    act i 0 0 e z = if z.1 = 0 then (0,z.2+e) else z := by
  induction i,z using address_ind with
  | home i b => simp
  | next i j z hn ih =>
    rw [ite_eq_right hn, act_pack]
    by_cases hj : j = 0
    · have hz : z.1 ≠ 0 := fun h => hn ((pack_zero i j z).mpr ⟨hj,h⟩)
      simp [hj, ih, hz]
    · simp [hj]

@[simp] theorem act_id (i : ℕ) (z : X) : act i 0 0 0 z = z := by
  rw [act_lamp]
  split
  · rename_i h
    exact Prod.ext h.symm (add_zero _)
  · rfl

def directed (i : ℕ) (x y : ℤ) (e : Bit) : Perm where
  toFun := act i x y e
  invFun := act i (-x) (-y) (-e)
  left_inv z := by rw [← act_add, neg_add_cancel, neg_add_cancel, neg_add_cancel, act_id]
  right_inv z := by rw [← act_add, add_neg_cancel, add_neg_cancel, add_neg_cancel, act_id]

end Mixed

open Mixed in
/-- A realization of all levels by permutations of a common countable set. -/
def model : Tower where
  s := shift
  om := omegaAt
  hit := omega_hit
  reset := reset
  good := omega_good
  pack := pack
  home := pack_home
  R := rotate
  D := directed
  rzero := rotate_zero
  radd := rotate_add
  dzero i := Equiv.ext (act_id i)
  dadd i x y e a b f := Equiv.ext (act_add i x y e a b f)
  ract := rotate_pack
  dact := act_pack
  lamp := act_lamp 0 1

end K1012


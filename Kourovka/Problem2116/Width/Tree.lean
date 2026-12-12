import Width.Basic

noncomputable section
namespace Width

/-- When the tails above a level agree, preserve that fact and the ordered
ratio of the two digits at the level. -/
def Pres (p : Equiv.Perm X) : Prop :=
  ∀ (n : ℕ) (x y : X), Agree n x y →
    Agree n (p x) (p y) ∧ ((p x).1 n)⁻¹ * (p y).1 n = (x.1 n)⁻¹ * y.1 n

private theorem pres_one : Pres 1 :=
  fun _ _ _ h => ⟨h, rfl⟩

private theorem pres_mul {p q : Equiv.Perm X} (hp : Pres p) (hq : Pres q) :
    Pres (p * q) := by
  intro n x y h
  obtain ⟨h₁, e₁⟩ := hq n x y h
  obtain ⟨h₂, e₂⟩ := hp n (q x) (q y) h₁
  exact ⟨h₂, e₂.trans e₁⟩

/-- The group of permutations preserving the labels in both directions. -/
def G : Subgroup (Equiv.Perm X) where
  carrier := {p | Pres p ∧ Pres p⁻¹}
  one_mem' := ⟨pres_one, by rw [inv_one]; exact pres_one⟩
  mul_mem' := by
    intro p q hp hq
    refine ⟨pres_mul hp.1 hq.1, ?_⟩
    rw [mul_inv_rev]
    exact pres_mul hq.2 hp.2
  inv_mem' := by
    intro p hp
    refine ⟨hp.2, ?_⟩
    rw [inv_inv]
    exact hp.1

/-- The stabilizer of the identity string. -/
def B : Subgroup G where
  carrier := {g | g.val o = o}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g.val (h.val o) = o
    exact (congrArg g.val hh).trans hg
  inv_mem' := by
    intro g hg
    change g.val⁻¹ o = o
    exact Equiv.Perm.inv_eq_iff_eq.mpr (Eq.symm hg)

theorem keep (g : G) : Pres g.val := g.property.1

theorem low_iff (g : G) (n : ℕ) (hg : Low n (g.val o)) (x : X) :
    Low n (g.val x) ↔ Low n x := by
  constructor
  · intro hx
    have h : Agree n (g.val x) (g.val o) :=
      fun i hi => (hx i hi).trans (hg i hi).symm
    have h' := (g.property.2 n (g.val x) (g.val o) h).1
    change Agree n x o
    simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using h'
  · intro hx i hi
    exact ((keep g n x o hx).1 i hi).trans (hg i hi)

theorem fixed_digit (g : G) (hg : g ∈ B) (n : ℕ) (x : X) (hx : Low n x) :
    (g.val x).1 n = x.1 n := by
  have h := (keep g n o x (fun i hi => (hx i hi).symm)).2
  change g.val o = o at hg
  rw [hg] at h
  exact mul_left_cancel h

private def adjust (n : ℕ) (h : H) (x : X) : X :=
  ⟨fun i => if i = n then h * x.1 i else x.1 i, by
    obtain ⟨m, hm⟩ := x.property
    refine ⟨max n m, fun i hi => ?_⟩
    obtain ⟨hn, hm'⟩ := max_lt_iff.mp hi
    exact (ite_eq_right hn.ne').trans (hm i hm')⟩

private theorem adjust_one (n : ℕ) (x : X) : adjust n 1 x = x := by
  apply Subtype.ext
  funext i
  simp [adjust]

private theorem adjust_mul (n : ℕ) (h k : H) (x : X) :
    adjust n (h * k) x = adjust n h (adjust n k x) := by
  apply Subtype.ext
  funext i
  by_cases hi : i = n <;> simp [adjust, hi, mul_assoc]

private def digitPerm (n : ℕ) (h : H) : Equiv.Perm X where
  toFun := adjust n h
  invFun := adjust n h⁻¹
  left_inv x := by rw [← adjust_mul, inv_mul_cancel, adjust_one]
  right_inv x := by rw [← adjust_mul, mul_inv_cancel, adjust_one]

private theorem pres_digitPerm (n : ℕ) (h : H) : Pres (digitPerm n h) := by
  intro m x y hxy
  constructor
  · intro i hi
    change (adjust n h x).1 i = (adjust n h y).1 i
    simp only [adjust, hxy i hi]
  · by_cases hm : m = n
    · simp [digitPerm, adjust, hm, mul_assoc]
    · simp [digitPerm, adjust, hm]

/-- Multiply a single digit on the left, independently of all other digits. -/
def move (n : ℕ) : H →* G where
  toFun h := ⟨digitPerm n h, pres_digitPerm n h, pres_digitPerm n h⁻¹⟩
  map_one' := Subtype.ext (Equiv.ext (adjust_one n))
  map_mul' h k := Subtype.ext (Equiv.ext (adjust_mul n h k))

theorem move_at (n : ℕ) (h : H) (x : X) : ((move n h).val x).1 n = h * x.1 n :=
  ite_eq_left rfl

theorem move_off (n : ℕ) (h : H) (x : X) (i : ℕ) (hi : i ≠ n) :
    ((move n h).val x).1 i = x.1 i :=
  ite_eq_right hi

end Width

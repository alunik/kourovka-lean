import K1252.PeriodicBlock

/-! The finite triangular permutation groups of Section 2. -/
set_option autoImplicit false
noncomputable section
namespace K1252.Periodic

open K1252.Fiber

/-- Lexicographic chains with successive coordinates from the integers. -/
def C : ℕ → Type
  | 0 => Unit
  | d+1 => ℤ ×ₗ C d

instance chainOrder (d : ℕ) : LinearOrder (C d) :=
  Nat.rec (motive := fun n => LinearOrder (C n)) (inferInstanceAs (LinearOrder Unit))
    (fun n ih =>
      letI : LinearOrder (C n) := ih
      inferInstanceAs (LinearOrder (ℤ ×ₗ C n))) d

def origin : (d : ℕ) → C d
  | 0 => ()
  | d+1 => toLex (0, origin d)

instance (d : ℕ) : Inhabited (C d) := ⟨origin d⟩

/-- Triangular permutations, with each coordinate shift determined by its predecessors. -/
def W : (d : ℕ) → Perm (C d) → Prop
  | 0, _ => True
  | d+1, g => IsIntBlock (W d) g

theorem reverse (d : ℕ) : ReverseOn (W d) := by
  induction d with
  | zero =>
    intro ι _ T S _ y _
    funext i
    apply perm_ext
    intro x
    exact Subsingleton.elim (α := Unit) _ _
  | succ d ih => exact ReverseOn.block (P := W d) ih

theorem reverse_of_equiv {ι κ : Type} [Finite ι] {T : κ → Term ι} {S : ι → Term κ}
    (h : Split T S) (he : Nonempty (ι ≃ κ)) (d : ℕ)
    (y : κ → Perm (C d)) (hy : ∀ i, W d (y i)) :
    run T (run S y) = y :=
  ReverseOn.of_equiv (P := W d) (reverse d) h he y hy

def translate (s : ℤ) : Perm ℤ := MulOpposite.op (OrderIso.addRight s)

@[simp] theorem act_translate (z s : ℤ) : act z (translate s) = z + s := rfl

/-- Assemble an arbitrary family of lower-dimensional labels into one permutation. -/
def step (d : ℕ) (s : ℤ) (a : ℤ → Perm (C d)) : Perm (C (d+1)) :=
  assemble (D := ℤ) (B := C d) ⟨translate s, a⟩

theorem act_step (d : ℕ) (s : ℤ) (a : ℤ → Perm (C d)) (z : ℤ) (x : C d) :
    act (toLex (z,x)) (step d s a) = toLex (z + s, act x (a z)) := rfl

theorem W_step {d : ℕ} {a : ℤ → Perm (C d)} (s : ℤ) (ha : ∀ z, W d (a z)) :
    W (d+1) (step d s a) :=
  ⟨⟨translate s, a⟩, ha, rfl⟩

theorem W_succ_iff (d : ℕ) (g : Perm (C (d+1))) :
    W (d+1) g ↔ ∃ (s : ℤ) (a : ℤ → Perm (C d)), (∀ z, W d (a z)) ∧ step d s a = g := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨act 0 w.base, w.label, hw, ?_⟩
    have he : translate (act 0 w.base) = w.base := by
      apply perm_ext
      exact fun z => (act_add z w.base).symm
    unfold step
    rw [he]
  · rintro ⟨s, a, ha, rfl⟩
    exact W_step s ha

#print axioms reverse_of_equiv
end K1252.Periodic


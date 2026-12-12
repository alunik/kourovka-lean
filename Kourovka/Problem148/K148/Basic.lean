import Mathlib

/-! The two given maps, two auxiliary lattice permutations and the analytic test. -/
noncomputable section
namespace K148

abbrev F := FreeGroup Bool
abbrev Z := ℤ × ℤ
abbrev X (d : ℕ) := Fin d → ℝ
abbrev Space (d : ℕ) := X d × Z

def T : ℝ ≃o ℝ := OrderIso.addRight 1
def p : Z := (1, 1)

def U : Equiv.Perm Z where
  toFun z := (z.1 + 3*z.2, z.2)
  invFun z := (z.1 - 3*z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

def V : Equiv.Perm Z where
  toFun z := (z.1, z.2 + 3*z.1)
  invFun z := (z.1, z.2 - 3*z.1)
  left_inv z := by simp
  right_inv z := by simp

def line (b : ℝ ≃o ℝ) : F →* (ℝ ≃o ℝ) :=
  FreeGroup.lift (fun i : Bool => if i then b else T)

def lattice : F →* Equiv.Perm Z :=
  FreeGroup.lift (fun i : Bool => if i then V else U)

/-- Absence of a short nontrivial relation on a given open ray. -/
def Moves (b : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) : Prop :=
  ∀ w : F, w ≠ 1 → FreeGroup.norm w < n → ∃ t : ℝ, a < t ∧ line b w t ≠ t

/-- Height n with errors bounded by one. No word maps enter this definition. -/
def Test (b : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ q : X d, (∀ i, a < q i) ∧
  ∃ f : Space d → ℝ, Continuous f ∧ HasCompactSupport f ∧
    (∀ z : Z, f (q, z) = if z = p then (n : ℝ) else 0) ∧
    (∀ (x : X d) (z : Z), |f ((fun i => x i + 1), U z) - f (x,z)| ≤ 1) ∧
    (∀ (x : X d) (z : Z), |f ((fun i => b (x i)), V z) - f (x,z)| ≤ 1)

end K148

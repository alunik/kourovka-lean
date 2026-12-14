import K739.Defs

noncomputable section
open Matrix Equiv
namespace K739
abbrev Ix (X : Type) := X × X ⊕ X × X ⊕ X × X ⊕ X

def equations {X : Type} (o : X) (a b : Perm X) (s t : ℕ) (y : V X) : Ix X → ℚ :=
  let r := a * b
  let w := a ^ s * b * a ^ t * b
  let z := act (a ^ s) y + act (a ^ s * b * a ^ t) y
  Sum.elim (y + act b y)
    (Sum.elim (act a y + act r (act a y) + act (r ^ 2) (act a y))
     (Sum.elim (z + act w z) (fun u => y (o, u))))

def system {X : Type} (o : X) (a b : Perm X) (s t : ℕ) : V X →ₗ[ℚ] (Ix X → ℚ) where
  toFun := equations o a b s t
  map_add' y z := by
    funext i
    rcases i with i | i | i | i <;> simp [equations, act] <;> ring
  map_smul' k y := by
    funext i
    rcases i with i | i | i | i <;> simp [equations, act] <;> ring

theorem system_zero {X : Type} (o : X) (a b : Perm X) (s t : ℕ) (y : V X) :
    system o a b s t y = 0 ↔ Rows a b s t y ∧ ∀ u, y (o,u) = 0 := by
  constructor
  · intro h
    exact ⟨⟨funext fun i => congrFun h (.inl i),
            funext fun i => congrFun h (.inr (.inl i)),
            funext fun i => congrFun h (.inr (.inr (.inl i)))⟩,
          fun i => congrFun h (.inr (.inr (.inr i)))⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    funext i
    rcases i with i | i | i | i
    · exact congrFun h₁ i
    · exact congrFun h₂ i
    · exact congrFun h₃ i
    · exact h₄ i

variable (p : ℕ) [Fact p.Prime] (s t : ℕ)

/-- Three families of relation rows and one family of normalization rows. -/
def residueMatrix : Matrix (Ix (Pt p)) (Pt p × Pt p) ℚ :=
  LinearMap.toMatrix' (system none (A p) (B p) s t)

/-- Integer-valued Gram determinant, computed in the rationals. -/
def delta : ℚ := ( (residueMatrix p s t)ᵀ * residueMatrix p s t ).det

theorem delta_iff : delta p s t ≠ 0 ↔ Test p s t := by
  let M := residueMatrix p s t
  have gram (y : V (Pt p)) : (Mᵀ * M) *ᵥ y = 0 ↔ M *ᵥ y = 0 := by
    change y ∈ LinearMap.ker (Mᵀ * M).mulVecLin ↔ y ∈ LinearMap.ker M.mulVecLin
    rw [Matrix.ker_mulVecLin_transpose_mul_self]
  have rows (y : V (Pt p)) : M *ᵥ y = 0 ↔
      Rows (A p) (B p) s t y ∧ ∀ u, y (none, u) = 0 := by
    rw [← system_zero]
    exact iff_of_eq (congrArg (· = 0)
      (LinearMap.toMatrix'_mulVec (system none (A p) (B p) s t) y))
  change (Mᵀ * M).det ≠ 0 ↔ _
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h y hy hg
    by_contra hn
    exact h ⟨y, hn, (gram y).mpr ((rows y).mpr ⟨hy,hg⟩)⟩
  · rintro h ⟨y,hn,hy⟩
    obtain ⟨h₁,h₂⟩ := (rows y).mp ((gram y).mp hy)
    exact hn (h y h₁ h₂)

end K739

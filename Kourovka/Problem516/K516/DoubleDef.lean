import K516.Progression

/-! The path group for the algebraic version of the progression construction.
An independent pair of letters is used at each rule, including the diagonal.
Odd vertex labels prevent a transition to either unused zero coordinate. -/

noncomputable section
namespace K516.Double

variable (P : Progressions)

abbrev I := Option (Fin P.r)
abbrev Tag := I P × Bool
abbrev K := FreeGroup (Tag P × ℤ)
abbrev D := Multiplicative (ℤ × ℤ)

def code (x : ℤ) : ℤ := 2*x+1

def source : I P → Bool → ℤ → ℤ
  | none, _, k => k
  | some i, false, k => (P.rule i).src k
  | some i, true, k => (P.rule i).dst k

def edge (i : I P) (s : Bool) (x y : ℤ) : Prop :=
  ∃ k : ℤ, x = source P i s k ∧ y = source P i (!s) k

/-- A path with no repeated edge tag, ending on the first side. -/
inductive Walk : Bool → ℤ → Option (I P) → ℤ → ℕ → Prop
  | nil {x prev} : Walk false x prev x 0
  | cons {s x y z prev i n} (h : edge P i s x y) (hne : prev ≠ some i)
      (tail : Walk (!s) y (some i) z n) : Walk s x prev z (n+1)

def delta (d : D) (t : Tag P) : ℤ :=
  if t.2 then d.toAdd.1 else d.toAdd.2

def shift (d : D) : (Tag P × ℤ) ≃ (Tag P × ℤ) where
  toFun z := (z.1, z.2 + delta P d z.1)
  invFun z := (z.1, z.2 - delta P d z.1)
  left_inv z := by simp
  right_inv z := by simp

def act : D →* MulAut (K P) where
  toFun d := FreeGroup.freeGroupCongr (shift P d)
  map_one' := by
    have h : shift P 1 = Equiv.refl _ := by
      apply Equiv.ext
      intro z
      simp [shift, delta]
    rw [h, FreeGroup.freeGroupCongr_refl]
    rfl
  map_mul' d e := by
    have h : shift P (d*e) = (shift P e).trans (shift P d) := by
      apply Equiv.ext
      intro z
      simp [shift, delta]
      split <;> abel
    rw [h, ← FreeGroup.freeGroupCongr_trans]
    rfl

@[simp] theorem act_of (d : D) (t : Tag P) (m : ℤ) :
    act P d (FreeGroup.of (t,m)) = FreeGroup.of (t,m + delta P d t) := rfl

abbrev J := SemidirectProduct (K P) D (act P)

def tr (x y : ℤ) : J P := SemidirectProduct.inr (Multiplicative.ofAdd (x,y))
def b (x : ℤ) : J P := tr P x 0
def letter (t : Tag P) : J P := SemidirectProduct.inl (FreeGroup.of (t, (0 : ℤ)))
def V : Subgroup (J P) := Subgroup.closure (Set.range (letter P))

def period (i : I P) : J P :=
  tr P (code (source P i false 1) - code (source P i false 0))
    (code (source P i true 0) - code (source P i true 1))

def offset (i : I P) : J P :=
  tr P (code (source P i false 0)) (-code (source P i true 0))

/-- The two generators per rule are the cylinder period and the crossing at parameter zero. -/
def gen (t : Tag P) : J P :=
  letter P (t.1,false) * (if t.2 then offset P t.1 else period P t.1) * (letter P t)⁻¹

def embed : FreeGroup (Tag P) →* J P := FreeGroup.lift (gen P)
def U : Subgroup (J P) := (embed P).range

end K516.Double

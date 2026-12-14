import K516.Coproduct

/-! A stable letter indexed by cosets, with the ambient group acting by translation. -/

noncomputable section
namespace K516.Orbit

variable {J Ω ι : Type} [Group J]

/-- The permutation action on the free group on a left group set. -/
def shift (J Ω : Type) [Group J] [MulAction J Ω] : J →* MulAut (FreeGroup Ω) where
  toFun a := FreeGroup.freeGroupCongr (MulAction.toPermHom J Ω a)
  map_one' := by rw [map_one]; exact FreeGroup.freeGroupCongr_refl
  map_mul' a b := by
    rw [map_mul]
    exact (FreeGroup.freeGroupCongr_trans (MulAction.toPermHom J Ω b) (MulAction.toPermHom J Ω a)).symm

@[simp] theorem shift_of [MulAction J Ω] (a : J) (o : Ω) :
    shift J Ω a (FreeGroup.of o) = FreeGroup.of (a • o) := FreeGroup.map.of

abbrev act (V : Subgroup J) : J →* MulAut (FreeGroup (J ⧸ V)) := shift J (J ⧸ V)

abbrev H (V : Subgroup J) := SemidirectProduct (FreeGroup (J ⧸ V)) J (act V)

abbrev base (V : Subgroup J) : J →* H V := SemidirectProduct.inr

def e (V : Subgroup J) (g : J) : H V := SemidirectProduct.inl (FreeGroup.of (g : J ⧸ V))

theorem e_mul (V : Subgroup J) (a g : J) :
    e V (a * g) = base V a * e V g * (base V a)⁻¹ := by
  rw [← map_inv]
  have h := SemidirectProduct.inl_aut (φ := act V) a (FreeGroup.of (g : J ⧸ V))
  rw [shift_of] at h
  exact h

theorem e_eq (V : Subgroup J) {g k : J} (h : (g : J ⧸ V) = (k : J ⧸ V)) :
    e V g = e V k := by simp only [e, h]

def adjoin (V : Subgroup J) (u : ι → J) (g : J) : Option ι → H V
  | none => e V g
  | some i => base V (u i)

abbrev Z2 := Multiplicative ℤ × Multiplicative ℤ

def t : Z2 := (Multiplicative.ofAdd 1, 1)
def s : Z2 := (1, Multiplicative.ofAdd 1)

/-- Attach a generator and a conjugated generator from the same abelian factor. -/
def testTuple (u : ι → J) (x : J) : Option (Option ι) → CP J Z2
  | none => CP.left J Z2 x * CP.right J Z2 s * (CP.left J Z2 x)⁻¹
  | some none => CP.right J Z2 t
  | some (some i) => CP.left J Z2 (u i)

abbrev tuple (V : Subgroup J) (u : ι → J) (g x : J) : Option (Option (Option ι)) → CP (H V) Z2 :=
  testTuple (adjoin V u g) (e V x)

end K516.Orbit

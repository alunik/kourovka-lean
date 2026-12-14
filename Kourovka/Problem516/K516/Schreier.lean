import K516.Wreath

noncomputable section
namespace K516

variable {A B : Type*} [Group A] [Group B]

namespace Schreier

abbrev Q := FreeGroup (Fin 4)
abbrev letter (i : Fin 4) : Q := FreeGroup.of i

/-- The three conjugates of the first generator and the closing edge of the cycle. -/
def basis : Q →* F := FreeGroup.lift ![x, y*x*y⁻¹, (y*y)*x*(y*y)⁻¹, y*y*y]

/-- The universal two marked elements over the four free letters. -/
def universal : F →* W Q := FreeGroup.lift fun b : Bool =>
  if b then second (letter 0) (letter 1) (letter 2) (letter 3)
  else first (letter 0) (letter 1) (letter 2) (letter 3)

theorem universal_x : universal x = ⟨![letter 0, letter 1, letter 2], 1⟩ := by
  rw [x, universal, FreeGroup.lift_apply_of]
  rfl

theorem universal_y : universal y = ⟨![1, 1, letter 3], Multiplicative.ofAdd 1⟩ := by
  rw [y, universal, FreeGroup.lift_apply_of]
  rfl

def index : F →* Multiplicative (Fin 3) :=
  FreeGroup.lift (fun b : Bool => if b then Multiplicative.ofAdd 1 else 1)

def diagonal : F →* W F where
  toFun z := ⟨fun _ => z, index z⟩
  map_one' := SemidirectProduct.ext rfl (map_one index)
  map_mul' _ _ := SemidirectProduct.ext rfl (map_mul index _ _)

/-- Reading after substituting the four loops recovers the original word, up to conjugation. -/
theorem recover :
    (W.map basis).comp universal =
      (MulAut.conj (⟨![1, y, y*y], 1⟩ : W F)).toMonoidHom.comp diagonal := by
  apply FreeGroup.ext_hom
  intro b
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hx : index x = 1 := by rw [index, x, FreeGroup.lift_apply_of]; rfl
  have hy : index y = Multiplicative.ofAdd 1 := by rw [index, y, FreeGroup.lift_apply_of]; rfl
  cases b
  · change W.map basis (universal x) = _ * diagonal x * _
    rw [universal_x]
    apply SemidirectProduct.ext
    · funext i
      change basis (![letter 0, letter 1, letter 2] i) =
        (![1,y,y*y] i * x) * (![1,y,y*y] ((i + (1 * index x).toAdd) + ((1 : Multiplicative (Fin 3))⁻¹).toAdd))⁻¹
      rw [hx]
      fin_cases i <;> simp [basis, letter]
    · change (1 : Multiplicative (Fin 3)) = 1 * index x * 1⁻¹
      simp [hx]
  · change W.map basis (universal y) = _ * diagonal y * _
    rw [universal_y]
    apply SemidirectProduct.ext
    · funext i
      change basis (![1, 1, letter 3] i) =
        (![1,y,y*y] i * y) * (![1,y,y*y] ((i + (1 * index y).toAdd) + ((1 : Multiplicative (Fin 3))⁻¹).toAdd))⁻¹
      rw [hy]
      fin_cases i <;> simp [basis, letter]
    · change (Multiplicative.ofAdd 1 : Multiplicative (Fin 3)) = 1 * index y * 1⁻¹
      simp [hy]

theorem universal_injective : Function.Injective universal := by
  intro a b h
  have h' : (W.map basis).comp universal a = (W.map basis).comp universal b :=
    congrArg (W.map basis) h
  rw [recover, MonoidHom.comp_apply, MonoidHom.comp_apply] at h'
  have hd : diagonal a = diagonal b := (MulAut.conj _).injective h'
  exact congrArg (fun w : W F => w.left 0) hd

theorem universal_eval (p q u v : A) :
    (W.map (FreeGroup.lift ![p,q,u,v])).comp universal =
      FreeGroup.lift (fun b : Bool => if b then second p q u v else first p q u v) := by
  apply FreeGroup.ext_hom
  intro b
  cases b <;> simp [universal, letter]


/-- The change of Schreier letters when the basepoint moves one step. -/
def shift : Q →* Q := FreeGroup.lift
  ![letter 1, letter 2, letter 3 * letter 0 * (letter 3)⁻¹, letter 3]

theorem shift_surjective : Function.Surjective shift := by
  let back : Q →* Q := FreeGroup.lift
    ![(letter 3)⁻¹ * letter 2 * letter 3, letter 0, letter 1, letter 3]
  have eq : shift.comp back = MonoidHom.id Q := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [back, shift, letter, mul_assoc]
  exact fun z => ⟨back z, DFunLike.congr_fun eq z⟩

/-- The three coordinate readings of a word on the four loops. -/
def readings : Q →* W Q where
  toFun z := ⟨![z, shift z, shift (shift z)], 1⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    simp only [map_one]
    fin_cases i <;> rfl
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ (one_mul _).symm
    funext i
    simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, Pi.mul_apply, map_mul]
    fin_cases i <;> rfl

theorem universal_basis : universal.comp basis = readings := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
    simp only [MonoidHom.comp_apply, basis, FreeGroup.lift_apply_of, Fin.zero_eta,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, map_mul, map_inv, universal_x, universal_y]
    <;> apply SemidirectProduct.ext
  all_goals
    first
    | funext k; fin_cases k <;>
        simp [readings, shift, letter, universal_x, universal_y, SemidirectProduct.mul_left,
          SemidirectProduct.inv_left, W.act_apply, mul_assoc,
          -SemidirectProduct.mk_eq_inl_mul_inr]
    | simp [readings, universal_x, universal_y, -SemidirectProduct.mk_eq_inl_mul_inr]
  all_goals rfl

def rot : W Q := ⟨1, Multiplicative.ofAdd 1⟩

/-- Move the first-coordinate injection back to coordinates two and three. -/
theorem readings_eq (z : Q) :
    readings z = j z * (rot⁻¹ * j (shift z) * rot) *
      (rot * j (shift (shift z)) * rot⁻¹) := by
  have roti : rot⁻¹ = (⟨1, Multiplicative.ofAdd 2⟩ : W Q) := by
    refine SemidirectProduct.ext ?_ rfl
    simp [rot, -SemidirectProduct.mk_eq_inl_mul_inr]
  rw [roti]
  apply SemidirectProduct.ext
  · funext i
    fin_cases i <;> simp [readings, j, rot, -SemidirectProduct.mk_eq_inl_mul_inr]
  · rfl

theorem basis_injective : Function.Injective basis := by
  intro a b h
  have h' : universal.comp basis a = universal.comp basis b := congrArg universal h
  rw [universal_basis] at h'
  exact congrArg (fun w : W Q => w.left 0) h'

end Schreier

theorem step_forward {p q u v : A} (h : FreeFour p q u v) :
    FreePair (first p q u v) (second p q u v) := by
  unfold FreePair
  rw [← Schreier.universal_eval]
  exact (W.map_injective _ h).comp Schreier.universal_injective

end K516

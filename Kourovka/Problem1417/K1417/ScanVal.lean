import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Ring

/-!
The scanner stores the net vertical displacement and the three entries
(1,2), (2,3), (1,3) of a unitriangular matrix at every initial height.
-/

namespace K1417.Scan

open scoped commutatorElement

@[ext] structure Val where
  height : ℤ
  left : ℤ → ℤ
  right : ℤ → ℤ
  top : ℤ → ℤ

namespace Val

instance : One Val where
  one := ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩

instance : Mul Val where
  mul a b :=
    ⟨a.height + b.height, fun h => a.left h + b.left (h + a.height),
      fun h => a.right h + b.right (h + a.height),
      fun h => a.top h + b.top (h + a.height) + a.left h * b.right (h + a.height)⟩

instance : Inv Val where
  inv a :=
    ⟨-a.height, fun h => -a.left (h - a.height), fun h => -a.right (h - a.height),
      fun h => -a.top (h - a.height) + a.left (h - a.height) * a.right (h - a.height)⟩

@[simp] theorem height_one : (1 : Val).height = 0 := rfl
@[simp] theorem left_one (h : ℤ) : (1 : Val).left h = 0 := rfl
@[simp] theorem right_one (h : ℤ) : (1 : Val).right h = 0 := rfl
@[simp] theorem top_one (h : ℤ) : (1 : Val).top h = 0 := rfl
@[simp] theorem height_mul (a b : Val) : (a * b).height = a.height + b.height := rfl
@[simp] theorem left_mul (a b : Val) (h : ℤ) :
    (a * b).left h = a.left h + b.left (h + a.height) := rfl
@[simp] theorem right_mul (a b : Val) (h : ℤ) :
    (a * b).right h = a.right h + b.right (h + a.height) := rfl
@[simp] theorem top_mul (a b : Val) (h : ℤ) :
    (a * b).top h = a.top h + b.top (h + a.height) + a.left h * b.right (h + a.height) :=
  rfl
@[simp] theorem height_inv (a : Val) : a⁻¹.height = -a.height := rfl
@[simp] theorem left_inv (a : Val) (h : ℤ) : a⁻¹.left h = -a.left (h - a.height) := rfl
@[simp] theorem right_inv (a : Val) (h : ℤ) : a⁻¹.right h = -a.right (h - a.height) := rfl
@[simp] theorem top_inv (a : Val) (h : ℤ) :
    a⁻¹.top h = -a.top (h - a.height) + a.left (h - a.height) * a.right (h - a.height) := rfl

instance : Group Val where
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    ext <;> simp [add_assoc]
    ring

/-- The centre of the subgroup of scans of net height zero. -/
def central : Subgroup Val where
  carrier := {a | a.height = 0 ∧ (∀ h, a.left h = 0) ∧ (∀ h, a.right h = 0)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, la, ra⟩ ⟨hb, lb, rb⟩
    simp [ha, hb, la, lb, ra, rb]
  inv_mem' := by
    rintro a ⟨ha, la, ra⟩
    simp [ha, la, ra]

theorem height_comm (a b : Val) : (⁅a, b⁆).height = 0 := by
  simp only [commutatorElement_def, height_mul, height_inv]
  ring

theorem comm_central {a b : Val} (ha : a.height = 0) (hb : b.height = 0) :
    ⁅a, b⁆ ∈ central := by
  refine ⟨height_comm a b, ?_, ?_⟩
  · intro h
    simp [commutatorElement_def, ha, hb]
  · intro h
    simp [commutatorElement_def, ha, hb]

theorem comm_top {a b : Val} (ha : a.height = 0) (hb : b.height = 0) (h : ℤ) :
    (⁅a, b⁆).top h = a.left h * b.right h - b.left h * a.right h := by
  simp [commutatorElement_def, ha, hb]
  ring

theorem comm_eq {a b u v : Val} (ha : a.height = 0) (hb : b.height = 0)
    (hu : u ∈ central) (hv : v ∈ central) :
    ⁅a * u, b * v⁆ = ⁅a, b⁆ := by
  have hu0 : u.height = 0 := hu.1
  have hv0 : v.height = 0 := hv.1
  have hau : (a * u).height = 0 := by simp [ha, hu0]
  have hbv : (b * v).height = 0 := by simp [hb, hv0]
  have h₁ := comm_central hau hbv
  have h₂ := comm_central ha hb
  apply Val.ext
  · rw [height_comm, height_comm]
  · funext h
    exact (h₁.2.1 h).trans (h₂.2.1 h).symm
  · funext h
    exact (h₁.2.2 h).trans (h₂.2.2 h).symm
  · funext h
    rw [comm_top hau hbv, comm_top ha hb]
    simp [hu.2.1, hu.2.2, hv.2.1, hv.2.2]

end Val
end K1417.Scan

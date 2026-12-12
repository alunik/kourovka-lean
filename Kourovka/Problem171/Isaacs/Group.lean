import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! The class-two group and its two tensor parameters. -/
noncomputable section
set_option autoImplicit false
namespace Isaacs

abbrev E (K : Type) := K × K
abbrev D (F : Type) := F × F × F

@[ext] structure V (K : Type) where
  x : E K
  y : E K
  z : E K

variable {F K : Type} [Field F] [Field K]

def coords : V K ≃ E K × E K × E K where
  toFun v := (v.x,v.y,v.z)
  invFun u := ⟨u.1,u.2.1,u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite K] : Finite (V K) := Finite.of_injective _ (coords (K := K)).injective

omit [Field K] in
theorem size_V : Nat.card (V K) = Nat.card K ^ 6 := by
  rw [Nat.card_congr (coords (K := K))]
  simp only [E, Nat.card_prod]
  ring

def B (s t : E K) : E K := s.1 • t + t.1 • s

def mult (g h : V K) : V K :=
  ⟨g.x+h.x,g.y+h.y,g.z+h.z+(B g.x h.y - B g.y h.x)⟩

def opp (g : V K) : V K := ⟨-g.x,-g.y,-g.z⟩

instance : Group (V K) where
  mul := mult
  one := ⟨0,0,0⟩
  inv := opp
  mul_assoc a b c := by
    change mult (mult a b) c = mult a (mult b c)
    ext <;> simp [mult,B] <;> ring
  one_mul a := by
    change mult ⟨0,0,0⟩ a = a
    simp [mult,B]
  mul_one a := by
    change mult a ⟨0,0,0⟩ = a
    simp [mult,B]
  inv_mul_cancel a := by
    change mult (opp a) a = ⟨0,0,0⟩
    ext <;> simp [mult,opp,B] <;> ring

def scale (g : V K) (a : K) : V K := ⟨a • g.x, a • g.y, a • g.z⟩

@[simp] theorem scale_one (g : V K) : scale g 1 = g := by simp [scale]
@[simp] theorem scale_zero (g : V K) : scale g 0 = 1 := by
  change _ = V.mk 0 0 0
  simp [scale]

theorem scale_comp (g : V K) (a b : K) : scale (scale g a) b = scale g (b*a) := by
  simp [scale, mul_smul]

theorem scale_add (g : V K) (a b : K) : scale g (a+b) = scale g a * scale g b := by
  change _ = mult _ _
  ext <;> simp [scale,mult,B] <;> ring

theorem scale_inj {g : V K} (hg : g ≠ 1) : Function.Injective (scale g) := by
  intro a b h
  by_contra hab
  apply hg
  change g = V.mk 0 0 0
  have aux : ∀ t : E K, a • t = b • t → t = 0 := by
    intro t ht
    by_contra hn
    exact hab (smul_left_injective K hn ht)
  exact V.ext (aux _ (congrArg V.x h)) (aux _ (congrArg V.y h)) (aux _ (congrArg V.z h))

variable [Algebra F K]

def tensor (h : D F) (t : E K) : V K := ⟨h.1 • t, h.2.1 • t, h.2.2 • t⟩

@[simp] theorem tensor_zero (h : D F) : tensor h (0 : E K) = 1 := by
  change _ = V.mk 0 0 0
  simp [tensor]

@[simp] theorem zero_tensor (t : E K) : tensor (0 : D F) t = 1 := by
  change _ = V.mk 0 0 0
  simp [tensor]

theorem tensor_right {h : D F} (hh : h ≠ 0) :
    Function.Injective (tensor (K := K) h) := by
  intro s t hs
  by_contra hn
  apply hh
  have aux : ∀ a : F, a • s = a • t → a = 0 := by
    intro a ha
    by_contra h
    exact hn (smul_right_injective (E K) h ha)
  exact Prod.ext (aux _ (congrArg V.x hs))
    (Prod.ext (aux _ (congrArg V.y hs)) (aux _ (congrArg V.z hs)))

theorem tensor_left {t : E K} (ht : t ≠ 0) :
    Function.Injective (fun h : D F => tensor h t) := by
  intro h k e
  exact Prod.ext (smul_left_injective F ht (congrArg V.x e))
    (Prod.ext (smul_left_injective F ht (congrArg V.y e))
              (smul_left_injective F ht (congrArg V.z e)))

theorem tensor_smul (h : D F) (t : E K) (a : F) :
    tensor h (a • t) = tensor (a • h) t := by
  ext <;> simp [tensor, Algebra.smul_def] <;> ring

theorem scale_tensor (h : D F) (t : E K) (a : K) :
    scale (tensor h t) a = tensor h (a • t) := by
  simp only [scale,tensor,smul_comm a]

theorem tensor_add (h : D F) (s t : E K) :
    tensor h (s+t) = tensor h s * tensor h t := by
  change _ = mult _ _
  ext <;> simp [tensor,mult,B,Algebra.smul_def] <;> ring

/-- A nonzero pure tensor determines both projective directions. -/
theorem factor {h k : D F} {t u : E K} (hn : tensor h t ≠ 1)
    (e : tensor h t = tensor k u) :
    ∃ a : F, a ≠ 0 ∧ t = a • u ∧ k = a • h := by
  have ht : t ≠ 0 := fun z => hn (z ▸ tensor_zero h)
  have hu : u ≠ 0 := by intro z; apply hn; rw [e,z,tensor_zero]
  have hh : h ≠ 0 := by intro z; apply hn; rw [z,zero_tensor]
  have aux (r s : F) (hr : r ≠ 0) (eq : r • t = s • u) : ∃ a : F, t = a • u := by
    refine ⟨r⁻¹*s, ?_⟩
    rw [mul_smul, ← eq, inv_smul_smul₀ hr]
  obtain ⟨a,ha⟩ : ∃ a : F, t = a • u := by
    by_cases h₁ : h.1 = 0
    · by_cases h₂ : h.2.1 = 0
      · exact aux _ k.2.2 (show h.2.2 ≠ 0 from fun he => hh (Prod.ext h₁ (Prod.ext h₂ he))) (congrArg V.z e)
      · exact aux _ k.2.1 h₂ (congrArg V.y e)
    · exact aux _ k.1 h₁ (congrArg V.x e)
  refine ⟨a, fun he => ht (by rw [ha,he,zero_smul]), ha, tensor_left hu ?_⟩
  rw [ha,tensor_smul] at e
  exact e.symm

end Isaacs

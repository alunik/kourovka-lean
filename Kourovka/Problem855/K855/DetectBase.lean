import K855.Base

noncomputable section
namespace K855
universe u
open scoped Classical

/-- The subgroup with finite lamp support, for the regular left action. -/
def RestrictedWreath (X T : Type u) [Group X] [Group T] : Subgroup (X ≀ᵣ T) where
  carrier := {x | {t | x.left t ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change {t | x.left t ≠ 1}.Finite at hx
    change {t | y.left t ≠ 1}.Finite at hy
    apply (hx.union (hy.image (fun t => x.right * t))).subset
    intro t ht
    change x.left t * y.left (x.right⁻¹ * t) ≠ 1 at ht
    by_cases h : x.left t = 1
    · exact Or.inr ⟨x.right⁻¹ * t, by simpa [h] using ht, by simp⟩
    · exact Or.inl h
  inv_mem' := by
    intro x hx
    change {t | x.left t ≠ 1}.Finite at hx
    apply (hx.image (fun t => x.right⁻¹ * t)).subset
    intro t ht
    change (x.left (x.right * t))⁻¹ ≠ 1 at ht
    exact ⟨x.right * t, by simpa using ht, by simp⟩

variable {X T : Type u} [Group X] [Group T]

@[simp] theorem mem_restrictedWreath {x : X ≀ᵣ T} :
    x ∈ RestrictedWreath X T ↔ {t | x.left t ≠ 1}.Finite := Iff.rfl

namespace RestrictedWreath

def top (X : Type u) [Group X] (T : Type u) [Group T] :
    T →* ↥(RestrictedWreath X T) :=
  RegularWreathProduct.inl.codRestrict _ (by intro t; simp)

def proj (X : Type u) [Group X] (T : Type u) [Group T] :
    ↥(RestrictedWreath X T) →* T :=
  RegularWreathProduct.rightHom.comp (RestrictedWreath X T).subtype

@[simp] theorem coe_top (t : T) :
    (top X T t).val = RegularWreathProduct.inl t := rfl

@[simp] theorem proj_apply (x : ↥(RestrictedWreath X T)) :
    proj X T x = x.val.right := rfl

/-- A single lamp in the restricted wreath product. -/
def bulb (t : T) : X →* ↥(RestrictedWreath X T) where
  toFun x := ⟨⟨fun s => if s = t then x else 1, 1⟩, by
    apply (Set.finite_singleton t).subset
    intro s hs
    change (if s = t then x else 1) ≠ 1 at hs
    by_contra h
    exact hs (by simp [show s ≠ t from h])⟩
  map_one' := by
    apply Subtype.ext
    ext <;> simp
  map_mul' x y := by
    apply Subtype.ext
    ext s
    · by_cases h : s = t <;> simp [h]
    · simp

@[simp] theorem bulb_left (t : T) (x : X) (s : T) :
    (bulb t x).val.left s = if s = t then x else 1 := rfl

@[simp] theorem bulb_right (t : T) (x : X) :
    (bulb t x).val.right = 1 := rfl

end RestrictedWreath
end K855

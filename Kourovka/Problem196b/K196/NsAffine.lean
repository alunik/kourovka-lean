import K196.Pushout
import Mathlib.Algebra.Group.Int.Defs

/-!
# The integral translation cocycle for two compatible factor maps

We use explicit coordinates for the semidirect product of the additive
functions on Q by the right translation action. The pointwise cocycle
identities are all that the index argument needs.
-/

namespace K196.Ns

variable {G Q : Type*} [Group G] [Group Q]

@[ext]
structure Shift (Q : Type*) where
  base : Q
  coeff : Q → ℤ

instance : Group (Shift Q) where
  one := ⟨1, fun _ => 0⟩
  mul a b := ⟨a.base * b.base, fun q => a.coeff q + b.coeff (q * a.base)⟩
  inv a := ⟨a.base⁻¹, fun q => -a.coeff (q * a.base⁻¹)⟩
  one_mul a := by
    apply Shift.ext
    · exact one_mul a.base
    · funext q
      change 0 + a.coeff (q * 1) = a.coeff q
      rw [mul_one, zero_add]
  mul_one a := by
    apply Shift.ext
    · exact mul_one a.base
    · funext q
      exact add_zero _
  mul_assoc a b c := by
    apply Shift.ext
    · exact mul_assoc a.base b.base c.base
    · funext q
      change (a.coeff q + b.coeff (q * a.base)) + c.coeff (q * (a.base * b.base)) =
        a.coeff q + (b.coeff (q * a.base) + c.coeff (q * a.base * b.base))
      rw [mul_assoc, add_assoc]
  inv_mul_cancel a := by
    apply Shift.ext
    · exact inv_mul_cancel _
    · funext q
      exact neg_add_cancel (a.coeff (q * a.base⁻¹))

def project (Q : Type*) [Group Q] : Shift Q →* Q where
  toFun := Shift.base
  map_one' := rfl
  map_mul' _ _ := rfl

def shiftHom (π : G →* Q) (v : Q → ℤ) : G →* Shift Q where
  toFun g := ⟨π g, fun q => v (q * π g) - v q⟩
  map_one' := by
    apply Shift.ext
    · exact map_one π
    · funext q
      change v (q * π 1) - v q = 0
      rw [map_one, mul_one, sub_self]
  map_mul' g h := by
    apply Shift.ext
    · exact map_mul π g h
    · funext q
      change v (q * π (g*h)) - v q =
        v (q * π g) - v q + (v (q * π g * π h) - v (q * π g))
      rw [map_mul, mul_assoc, add_comm, sub_add_sub_cancel]

/-- Build the cocycle using the universal property. -/
theorem cocycle_exists {A : Bool → Subgroup G} (hA : ProperAmalgam A)
    (π : G →* Q) (v : Q → ℤ)
    (hv : ∀ q : Q, ∀ a ∈ A true ⊓ A false, v (q * π a) = v q) :
    ∃ c : G → Q → ℤ, (∀ g h q, c (g*h) q = c g q + c h (q * π g)) ∧
      (∀ g ∈ A true, ∀ q, c g q = 0) ∧
      (∀ g ∈ A false, ∀ q, c g q = v (q * π g) - v q) := by
  let f := (shiftHom π 0).comp (A true).subtype
  let g := (shiftHom π v).comp (A false).subtype
  have hfg :
      f.comp (Subgroup.inclusion (show A true ⊓ A false ≤ A true from inf_le_left)) =
      g.comp (Subgroup.inclusion (show A true ⊓ A false ≤ A false from inf_le_right)) := by
    apply MonoidHom.ext
    intro a
    apply Shift.ext
    · rfl
    · funext q
      change (0 : ℤ) - 0 = v (q * π a.val) - v q
      rw [hv q a.val a.property, sub_self, sub_self]
  obtain ⟨h, ⟨hf, hg⟩, _⟩ := hA.pushout (Shift Q) f g hfg
  have hp : (project Q).comp h = π := by
    apply Pushout.unique hA
    · rw [MonoidHom.comp_assoc, hf]
      rfl
    · rw [MonoidHom.comp_assoc, hg]
      rfl
  refine ⟨fun g => (h g).coeff, ?_, ?_, ?_⟩
  · intro a b q
    have hb : (h a).base = π a := DFunLike.congr_fun hp a
    dsimp only
    rw [map_mul]
    change (h a).coeff q + (h b).coeff (q * (h a).base) = _
    rw [hb]
  · intro a ha q
    have ht : h a = f ⟨a, ha⟩ := DFunLike.congr_fun hf ⟨a, ha⟩
    dsimp only
    rw [ht]
    exact sub_self (0 : ℤ)
  · intro a ha q
    have ht : h a = g ⟨a, ha⟩ := DFunLike.congr_fun hg ⟨a, ha⟩
    dsimp only
    rw [ht]
    rfl

end K196.Ns

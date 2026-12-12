import Rychkov.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false

namespace Rychkov

open Cardinal

universe u

/-- The image of an infinite integer power embeds in the powerset of its index type. -/
theorem size_of_image {I A : Type u} [Infinite I] [AddCommGroup A]
    (f : (I → ℤ) →+ A) (hf : Function.Surjective f) : Nonempty (A ↪ Set I) := by
  apply (Cardinal.le_def A (Set I)).mp
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_arrow, mk_int, lift_aleph0, lift_uzero, mk_set]
  exact (power_le_power_right (aleph0_le_mk I)).trans_eq (power_self_eq (aleph0_le_mk I))

/-- An infinite index type can be partitioned into two copies of itself. -/
theorem two_copies (I : Type u) [Infinite I] : Nonempty ((I ⊕ I) ≃ I) := by
  apply Cardinal.eq.mp
  rw [mk_sum, lift_id, add_eq_self (aleph0_le_mk I)]

end Rychkov

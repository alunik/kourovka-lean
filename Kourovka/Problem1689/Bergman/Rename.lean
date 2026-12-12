import Bergman.Coordinates
import Bergman.Slots

/-! Transporting the separate choices of fixed letters to one common board. -/

set_option autoImplicit false
namespace Bergman
open Tolstykh FreeGroup
universe u

/-- The well-founded relation and the reference coordinates are independent
of the automorphism. Only the renaming permutation depends on it. -/
theorem arrange (X : Type u) [Infinite X] :
    ∃ (e : Board X ≃ X) (r : X → X → Prop), WellFounded r ∧
      ∀ h : AutF X, LargeFix h → ∃ p : Equiv.Perm X,
        Ready e r (freeGroupCongr p * h * (freeGroupCongr p)⁻¹) := by
  obtain ⟨r, wf, pick⟩ := slots X
  have h1 : LargeFix (1 : AutF X) :=
    ⟨⟨fun x => ⟨x, rfl⟩, fun _ _ he => congrArg Subtype.val he⟩⟩
  obtain ⟨e, _⟩ := pick 1 h1
  refine ⟨e, r, wf, ?_⟩
  intro h hf
  obtain ⟨d, fixed, spare, earlier⟩ := pick h hf
  let p : Equiv.Perm X := d.symm.trans e
  let P : AutF X := freeGroupCongr p
  have rename (t : Board X) : P (of (d t)) = of (e t) := by
    simp [P, p, freeGroupCongr, FreeGroup.map.of]
  have conj (t : Board X) : (P * h * P⁻¹) (of (e t)) = P (h (of (d t))) := by
    rw [MulAut.mul_apply, MulAut.mul_apply, ← rename, MulAut.inv_apply_self]
  refine ⟨p, ?_⟩
  change Ready e r (P * h * P⁻¹)
  constructor
  · intro i k hk
    rw [conj, fixed i k hk, rename]
  · intro b
    rw [conj, spare, rename]
  · intro i a b hagree hspare
    rw [conj]
    -- Pull the test substitutions back along P. No equivariance of the
    -- chosen finite support function is required.
    refine foot_eq (h (of (d (.inl (i,1))))) (a.comp P.toMonoidHom)
      (b.comp P.toMonoidHom) ?_
    intro x hx
    obtain ⟨t, rfl⟩ := d.surjective x
    change a (P (of (d t))) = b (P (of (d t)))
    rw [rename]
    rcases t with ⟨j,k⟩ | z
    · exact hagree j k (or_iff_not_imp_left.mpr fun hk => earlier i j k hk hx)
    · exact hspare z

end Bergman

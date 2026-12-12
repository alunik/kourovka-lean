import K55.ExampleGroup
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Cofinite

/-! Consequences of the cyclic orbit and the semidirect product relations. -/

noncomputable section

namespace K55
open Multiplicative (ofAdd)
open SemidirectProduct

theorem A.squares (a : Multiplicative A) : ∃ b, a = b ^ 2 := by
  obtain ⟨b, h⟩ := double_surjective a.toAdd
  refine ⟨ofAdd b, ?_⟩
  rw [pow_two, ← ofAdd_add]
  exact congrArg ofAdd h.symm

theorem A.pow_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (fun a : Multiplicative A => a ^ d) := by
  intro a b h
  exact eq_of_pow_eq_pow_of_commute hd.ne' (Commute.all a b) h

theorem G.comp_inl_injective {B : Type*} [Group B] (φ : G →* B) (hi : Function.Injective φ) :
    Function.Injective (φ.comp (inl : Multiplicative A →* G)) :=
  hi.comp inl_injective

theorem G.conj_inl {B : Type*} [Group B] (φ : G →* B) (g : Γ) (a : Multiplicative A) :
    (φ.comp inr) g * (φ.comp inl) a * ((φ.comp inr) g)⁻¹ = (φ.comp inl) (action g a) := by
  simp only [MonoidHom.comp_apply, inl_aut, map_mul, map_inv]

section Additive

variable {B : Type*} [AddGroup B]

/-- A nonzero additive map with invariant kernel cannot kill any orbit generator. -/
theorem map_orbit_ne_zero (f : A →+ B) (hn : f ≠ 0)
    (hs : ∀ g a, f a = 0 → f (act g a) = 0) (g : Γ) : f (act g v₀) ≠ 0 := by
  intro e
  have h0 := hs g⁻¹ _ e
  rw [← act_mul, inv_mul_cancel, act_one] at h0
  apply hn
  apply AddMonoidHom.ext
  intro a
  change f a = 0
  refine orbit_induction (P := fun x => f x = 0) a (fun h => hs h _ h0) (map_zero f) ?_ ?_
  · intro x y hx hy
    rw [map_add, hx, hy, zero_add]
  · intro x hx
    rw [map_neg, hx, neg_zero]

theorem map_v_ne_zero (f : A →+ B) (hn : f ≠ 0)
    (hs : ∀ g a, f a = 0 → f (act g a) = 0) (n : ℕ) : f (v n) ≠ 0 :=
  map_orbit_ne_zero f hn hs (Γ.T^n)

/-- The three-term identity in an additive image, translated by an arbitrary element of H. -/
theorem map_act_v_rel (f : A →+ B) (n : ℕ) (h : H) :
    f (act (Γ.ι h) (v n)) =
      f (act (Γ.ι (h * (H.τ^n) H.X)) (v n)) +
      f (act (Γ.ι (h * (H.τ^n) H.Y)) (v n)) := by
  have e := congrArg (act (Γ.ι h)) (v_rel n)
  rw [act_add, ← act_mul, ← act_mul, ← map_mul, ← map_mul] at e
  exact (congrArg f e).trans (map_add f _ _)

end Additive

open Filter

/-- In any finite product at least one component sees infinitely many translates. -/
theorem exists_component_v_ne_zero {I : Type*} [Finite I] {B : I → Type*} [∀ i, AddGroup (B i)]
    (f : A →+ ∀ i, B i) (hn : f ≠ 0) (hs : ∀ g a, f a = 0 → f (act g a) = 0) :
    ∃ i, Set.Infinite {n : ℕ | f (v n) i ≠ 0} := by
  have h : ∃ᶠ n in atTop, ∃ i, f (v n) i ≠ 0 := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    by_contra he
    apply map_v_ne_zero f hn hs n
    funext i
    exact not_not.mp fun hi => he ⟨i, hi⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp h
  exact ⟨i, Nat.frequently_atTop_iff_infinite.mp hi⟩

end K55

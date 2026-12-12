import Mathlib

/-!
# The two-line density bound in the degree-p obstruction

The independent coordinates u,v are additive on products, so no quotient
choice or scalar action on the original group is required.
-/

namespace Kourovka1490.Power

open Finset

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Coordinates of the quotient by the derived subgroup in the chosen basis. -/
structure Plane (G : Type*) [Group G] (p : ℕ) where
  u : G → ZMod p
  v : G → ZMod p
  umul : ∀ g h, u (g*h) = u g + u h
  vmul : ∀ g h, v (g*h) = v g + v h
  onto : ∀ x y, ∃ g, u g = x ∧ v g = y

theorem coord_pow (u : G → ZMod p) (hu : ∀ g h, u (g*h) = u g + u h)
    (g : G) (n : ℕ) : u (g^n) = (n : ZMod p) * u g := by
  induction n with
  | zero =>
    have hz := hu 1 1
    rw [one_mul] at hz
    have hz' : u 1 = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    simp [hz']
  | succ n ih =>
    rw [pow_succ, hu, ih, Nat.cast_succ, add_mul, one_mul]

theorem normalize (π : Plane G p) {g : G} (hg : g^p = 1) (hu : π.u g ≠ 0) :
    ∃ h : G, h^p = 1 ∧ π.u h = 1 ∧ π.v h = (π.u g)⁻¹ * π.v g := by
  let n := ((π.u g)⁻¹).val
  have hn : (n : ZMod p) = (π.u g)⁻¹ := ZMod.natCast_zmod_val _
  refine ⟨g^n, ?_, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hg, one_pow]
  · rw [coord_pow π.u π.umul, hn, inv_mul_cancel₀ hu]
  · rw [coord_pow π.v π.vmul, hn]

section Counting

variable [Fintype G]

theorem fiber_bound (u : G → ZMod p) (hu : ∀ g h, u (g*h) = u g + u h)
    (hs : ∀ x, ∃ g, u g = x) :
    p * (univ.filter (fun g => u g = 0)).card ≤ Fintype.card G := by
  classical
  choose t ht using hs
  let F := univ.filter (fun g => u g = 0)
  have hz (g : ↥F) : u (g : G) = 0 := (mem_filter.mp g.property).2
  let f : ZMod p × ↥F → G := fun q => t q.1 * (q.2 : G)
  have hf : Function.Injective f := by
    rintro ⟨x,g⟩ ⟨y,h⟩ e
    change t x * (g : G) = t y * (h : G) at e
    have he := congrArg u e
    rw [hu, hu, ht, ht, hz, hz, add_zero, add_zero] at he
    subst y
    have hgh : g = h := Subtype.ext (mul_left_cancel e)
    rw [hgh]
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, ZMod.card, Fintype.card_coe, F] using hc

/-- One vertical line and one other line together have density at most 2/p. -/
theorem lines_bound [DecidableEq G] (π : Plane G p) (s : ZMod p)
    (hl : ∀ g : G, g^p = 1 → π.u g = 0 ∨ π.v g = s * π.u g) :
    p * (univ.filter (fun g : G => g^p = 1)).card ≤ 2 * Fintype.card G := by
  let w : G → ZMod p := fun g => π.v g - s * π.u g
  have hw : ∀ g h, w (g*h) = w g + w h := by
    intro g h
    dsimp [w]
    rw [π.vmul, π.umul, mul_add]
    abel
  have hu : ∀ x, ∃ g, π.u g = x := by
    intro x
    obtain ⟨g,hg,_⟩ := π.onto x 0
    exact ⟨g,hg⟩
  have hs : ∀ x, ∃ g, w g = x := by
    intro x
    obtain ⟨g,hg,hg'⟩ := π.onto 0 x
    exact ⟨g, by simp [w, hg, hg']⟩
  let U := univ.filter (fun g => π.u g = 0)
  let W := univ.filter (fun g => w g = 0)
  have hsub : univ.filter (fun g : G => g^p = 1) ⊆ U ∪ W := by
    intro g hg
    rcases hl g (mem_filter.mp hg).2 with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mpr h⟩))
  calc
    _ ≤ p * (U.card + W.card) :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _))
    _ = p * U.card + p * W.card := Nat.mul_add _ _ _
    _ ≤ Fintype.card G + Fintype.card G :=
      Nat.add_le_add (fiber_bound π.u π.umul hu) (fiber_bound w hw hs)
    _ = _ := (two_mul _).symm

/-- A unique normalized slope forces the density bound. -/
theorem density_of_unique [DecidableEq G] (π : Plane G p)
    (huniq : ∀ g h : G, g^p = 1 → h^p = 1 → π.u g = 1 → π.u h = 1 →
      π.v g = π.v h) :
    p * (univ.filter (fun g : G => g^p = 1)).card ≤ 2 * Fintype.card G := by
  by_cases hex : ∃ h : G, h^p = 1 ∧ π.u h = 1
  · obtain ⟨h,hh,hu⟩ := hex
    apply lines_bound π (π.v h)
    intro g hg
    by_cases hv : π.u g = 0
    · exact Or.inl hv
    right
    obtain ⟨k,hk,hku,hkv⟩ := normalize π hg hv
    rw [← huniq k h hk hh hku hu, hkv, mul_comm _ (π.u g), ← mul_assoc,
      mul_inv_cancel₀ hv, one_mul]
  · apply lines_bound π 0
    intro g hg
    left
    by_contra hv
    obtain ⟨h,hh,hu,_⟩ := normalize π hg hv
    exact hex ⟨h,hh,hu⟩

end Counting

variable {A : Type*} [AddCommGroup A]

/-- Clearing the factor two avoids division in the terminal group. -/
theorem slope_ne_zero {b c : A} (hp : 0 < p) (hc : c ≠ 0) (ht : p • c = 0)
    (hdiag : (2 : ℕ) • b = (p-1) • c) : b+c ≠ 0 := by
  have h : b+b+c = 0 := by
    rw [← two_nsmul, hdiag, ← succ_nsmul, Nat.sub_add_cancel hp, ht]
  intro hbc
  rw [add_assoc, hbc, add_zero] at h
  rw [h, zero_add] at hbc
  exact hc hbc

variable [Module (ZMod p) A]

theorem affine_unique {w a : A} (hw : w ≠ 0) {s t : ZMod p}
    (hs : a + s • w = 0) (ht : a + t • w = 0) : s = t := by
  have h : s • w = t • w := add_left_cancel (hs.trans ht.symm)
  have hz : (s-t) • w = 0 := by rw [sub_smul, h, sub_self]
  by_contra hne
  have he := congrArg (fun z : A => (s-t)⁻¹ • z) hz
  simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), hw] using he

/-- With a fixed constant term, the final diagonal relation forces all
normalized elements of order dividing p onto a single line. -/
theorem density [Fintype G] [DecidableEq G] (π : Plane G p)
    (a b c : A) (hc : c ≠ 0) (hdiag : (2 : ℕ) • b = (p-1) • c)
    (heq : ∀ g, g^p = 1 → π.u g = 1 → a + π.v g • b + π.v g • c = 0) :
    p * (univ.filter (fun g : G => g^p = 1)).card ≤ 2 * Fintype.card G := by
  have ht : p • c = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    simp
  have hw := slope_ne_zero (Fact.out : p.Prime).pos hc ht hdiag
  apply density_of_unique π
  intro g h hg hh hu hv
  apply affine_unique (a := a) hw
  · rw [smul_add, ← add_assoc]
    exact heq g hg hu
  · rw [smul_add, ← add_assoc]
    exact heq h hh hv

end Kourovka1490.Power

import Mathlib
import Kourovka1490.SpectralField

/-!
# Compactness of the two-derivations obstruction

A varying family of residue rings can be reduced modulo the ideal of sections
which vanish on a set in the ultrafilter. Eventual primality makes that ideal
prime, and divergence of the moduli gives characteristic zero. All hypotheses
on coefficient arrays can therefore be imposed separately at each fixed
tuple of natural indices.
-/

namespace Kourovka1490.Spectral
open Filter

universe u
variable {ι : Type u}

def negligible (U : Ultrafilter ι) (p : ι → ℕ) : Ideal (∀ s, ZMod (p s)) where
  carrier := {x | ∀ᶠ s in U, x s = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    change (∀ᶠ s in U, x s = 0) at hx
    change (∀ᶠ s in U, y s = 0) at hy
    change ∀ᶠ s in U, x s + y s = 0
    filter_upwards [hx, hy] with s hs ht
    rw [hs, ht, add_zero]
  smul_mem' := by
    intro r x hx
    change (∀ᶠ s in U, x s = 0) at hx
    change ∀ᶠ s in U, r s * x s = 0
    filter_upwards [hx] with s hs
    rw [hs, mul_zero]

theorem negligible_prime {U : Ultrafilter ι} {p : ι → ℕ}
    (hp : ∀ᶠ s in U, (p s).Prime) : (negligible U p).IsPrime where
  ne_top' := by
    intro ht
    have hm : (1 : ∀ s, ZMod (p s)) ∈ negligible U p := by rw [ht]; exact Submodule.mem_top
    change ∀ᶠ s in U, (1 : ZMod (p s)) = 0 at hm
    obtain ⟨s, hs, he⟩ := (hp.and hm).exists
    have : Fact (p s).Prime := ⟨hs⟩
    exact one_ne_zero he
  mem_or_mem' := by
    intro x y h
    change (∀ᶠ s in U, x s = 0) ∨ (∀ᶠ s in U, y s = 0)
    apply Ultrafilter.eventually_or.mp
    change ∀ᶠ s in U, x s * y s = 0 at h
    filter_upwards [hp, h] with s hs he
    have : Fact (p s).Prime := ⟨hs⟩
    exact mul_eq_zero.mp he

/-- Passing from a family of residue rings to a field in which equality is
exactly agreement on an ultrafilter-large set. -/
theorem reduction_to_field {U : Ultrafilter ι} {p : ι → ℕ}
    (hp : ∀ᶠ s in U, (p s).Prime) (hlim : Tendsto p U atTop)
    (goal : Prop)
    (reduce : ∀ (K : Type u) [Field K] [CharZero K] (q : (∀ s, ZMod (p s)) →+* K),
      (∀ x y, q x = q y ↔ ∀ᶠ s in U, x s = y s) → goal) : goal := by
  let I := negligible U p
  have : I.IsPrime := negligible_prime hp
  let A := (∀ s, ZMod (p s)) ⧸ I
  let K := FractionRing A
  let q : (∀ s, ZMod (p s)) →+* K := (algebraMap A K).comp (Ideal.Quotient.mk I)
  have hq (x y : ∀ s, ZMod (p s)) : q x = q y ↔ ∀ᶠ s in U, x s = y s := by
    change algebraMap A K (Ideal.Quotient.mk I x) =
      algebraMap A K (Ideal.Quotient.mk I y) ↔ _
    rw [(IsFractionRing.injective A K).eq_iff, Ideal.Quotient.eq]
    change (∀ᶠ s in U, x s - y s = 0) ↔ _
    simp only [sub_eq_zero]
  have : CharZero K := by
    constructor
    intro m n h
    rw [← map_natCast q m, ← map_natCast q n] at h
    obtain ⟨s, hs, he⟩ :=
      ((hlim.eventually (eventually_gt_atTop (max m n))).and ((hq _ _).mp h)).exists
    change max m n < p s at hs
    change (m : ZMod (p s)) = n at he
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show m < p s by omega),
        Nat.mod_eq_of_lt (show n < p s by omega)] at he
    exact he
  exact reduce K q hq

/-- Eventual laws suffice, with the set of good samples allowed to depend
on all the displayed indices. Witness pairs may depend on the tail index. -/
theorem ultrafilter_obstruction {U : Ultrafilter ι} {p : ι → ℕ} {k D : ℕ}
    {c : ∀ s, ℕ → ℕ → ZMod (p s)}
    (hp : ∀ᶠ s in U, (p s).Prime) (hlim : Tendsto p U atTop) (hk : 2 ≤ k)
    (h : ∀ i j, ∀ᶠ s in U, c s i j = c s (i+1) j + c s i (j+1))
    (hh : ∀ i j, ∀ᶠ s in U, c s i j = c s (i+k) j + c s i (j+k))
    (ha : ∀ i j, ∀ᶠ s in U, c s j i = -c s i j)
    (hj : ∀ i j r, ∀ᶠ s in U,
      c s i j * c s (i+j+D) r + c s j r * c s (j+r+D) i + c s r i * c s (r+i+D) j = 0)
    (hn : ∀ n : ℕ, ∃ i j, ∀ᶠ s in U, c s (i+n) (j+n) ≠ 0) : False := by
  apply reduction_to_field hp hlim
  intro K _ _ q hq
  let C (i j : ℕ) : ∀ s, ZMod (p s) := fun s => c s i j
  refine two_derivations (c := fun i j => q (C i j)) (D := D) hk ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [← map_add]
    exact (hq _ _).mpr (h i j)
  · intro i j
    rw [← map_add]
    exact (hq _ _).mpr (hh i j)
  · intro i j
    rw [← map_neg]
    exact (hq _ _).mpr (ha i j)
  · intro i j r
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_zero q]
    exact (hq _ _).mpr (hj i j r)
  · intro n
    obtain ⟨i, j, hij⟩ := hn n
    refine ⟨i, j, ?_⟩
    intro hz
    rw [← map_zero q] at hz
    obtain ⟨s, hne, he⟩ := (hij.and ((hq _ _).mp hz)).exists
    exact hne he

/-- For each tail a finite set of possible witness pairs suffices. There is
no requirement of a uniform bound as the starting index varies. -/
theorem fixed_witnesses {U : Ultrafilter ι} {p : ι → ℕ}
    {c : ∀ s, ℕ → ℕ → ZMod (p s)} (B : ℕ → ℕ)
    (h : ∀ n : ℕ, ∀ᶠ s in U, ∃ i ≤ B n, ∃ j ≤ B n, c s (i+n) (j+n) ≠ 0) :
    ∀ n : ℕ, ∃ i j, ∀ᶠ s in U, c s (i+n) (j+n) ≠ 0 := by
  intro n
  have hex : ∀ᶠ s in U, ∃ z : Fin (B n + 1) × Fin (B n + 1),
      c s (z.1.val+n) (z.2.val+n) ≠ 0 := by
    filter_upwards [h n] with s hs
    obtain ⟨i, hi, j, hj, hne⟩ := hs
    exact ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hne⟩
  obtain ⟨z, hz⟩ := Ultrafilter.eventually_exists_iff.mp hex
  exact ⟨z.1.val, z.2.val, hz⟩

end Kourovka1490.Spectral

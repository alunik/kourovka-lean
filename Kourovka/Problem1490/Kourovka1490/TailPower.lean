import Kourovka1489.LongPower

/-!
# The short class-two power computation

The index a starts at zero in gamma. The length-p interval ends at the
last nontrivial layer, so its p-th difference may be nonzero.
-/

namespace Kourovka1490.TailPower

open Kourovka1489 Kourovka1489.LongPower Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {a p i : ℕ}

/-- Successive right brackets with x, beginning at y. -/
def chain (x y : G) : ℕ → G
  | 0 => y
  | n+1 => ⁅chain x y n,x⁆

theorem chain_mem {y : G} (hy : y ∈ gamma G a) (x : G) (n : ℕ) :
    chain x y n ∈ gamma G (a+n) := by
  induction n with
  | zero => exact hy
  | succ n ih => exact Subgroup.commutator_mem_commutator ih (mem_top x)

theorem classTwo_exists [Finite G] (hp : p.Prime) (hg : IsPGroup p G) (ho : 2 < p)
    (ht : gamma G (a+a+1+a+1) = ⊥) : Nonempty (ClassTwo (gamma G a)) := by
  letI : Fact p.Prime := ⟨hp⟩
  let D := gamma G a
  obtain ⟨n,hn⟩ := (hg.to_subgroup D).exists_card_eq
  have hodd : Odd (Nat.card D) := by
    rw [hn]
    exact (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨k,hk⟩ := hodd
  have hc (u v w : D) : Commute u ⁅v,w⁆ := by
    change u * ⁅v,w⁆ = ⁅v,w⁆ * u
    apply D.subtype_injective
    rw [map_mul, map_mul, map_commutatorElement]
    exact (commute_comm u.property v.property w.property ht).eq
  have hz (u v : D) : ⁅u,v⁆^(2*k+1) = 1 := by
    rw [← hk]
    exact pow_card_eq_one' (x := ⁅u,v⁆)
  exact ⟨⟨k,hc,hz⟩⟩

variable (P : ClassTwo (gamma G a))

/-- The original lower central terms viewed additively inside the section. -/
def level (i : ℕ) : AddSubgroup (Linear P) where
  carrier := {v | (v.val : G) ∈ gamma G i}
  zero_mem' := (gamma G i).one_mem
  add_mem' := by
    intro v w hv hw
    change (v.val : G) ∈ gamma G i at hv
    change (w.val : G) ∈ gamma G i at hw
    change (gamma G a).subtype (P.op v.val w.val) ∈ gamma G i
    rw [ClassTwo.op, map_mul, map_mul, map_pow, map_commutatorElement]
    exact (gamma G i).mul_mem ((gamma G i).mul_mem hv hw)
      ((gamma G i).pow_mem (gamma_anti G (Nat.le_succ i)
        (Subgroup.commutator_mem_commutator hv (mem_top _))) _)
  neg_mem' := by
    intro v hv
    exact (gamma G i).inv_mem hv

theorem raise (x : G) (v : Linear P) (hv : v ∈ level P i) :
    difference (gamma G a) P x v ∈ level P (i+1) :=
  (difference_mem (i := i) (gamma G a) P x v hv).1

theorem raise_pow (x : G) (v : Linear P) (hv : v ∈ level P i) (n : ℕ) :
    (difference (gamma G a) P x ^ n) v ∈ level P (i+n) := by
  induction n with
  | zero => rw [pow_zero]; exact hv
  | succ n ih =>
    rw [pow_succ']
    exact raise P x _ ih

theorem vanished {v : Linear P} (hv : v ∈ level P i) (ht : gamma G i = ⊥) :
    v = 0 := by
  change (v.val : G) ∈ gamma G i at hv
  rw [ht, mem_bot] at hv
  exact Linear.ext (Subtype.ext hv)

theorem period {x : G} (hx : x^p ∈ Subgroup.center G) :
    (1 + difference (gamma G a) P x)^p = 1 := by
  have he : 1 + difference (gamma G a) P x = conjugation (gamma G a) P x := by
    unfold difference
    abel
  rw [he, conjugation_pow]
  apply AddMonoid.End.ext
  intro v
  apply Linear.ext
  change MulAut.conjNormal (H := gamma G a) (x ^ p) v.val = v.val
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, ← Subgroup.mem_center_iff.mp hx _, mul_inv_cancel_right]

/-- Descending induction absorbs the middle binomial terms in the image
of the next layer. This retains the degree-one term on the whole section. -/
theorem difference_identity (hp : p.Prime) (ht : gamma G (a+p+1) = ⊥)
    {x : G} (hx : x^p ∈ Subgroup.center G) (v : Linear P) :
    (difference (gamma G a) P x ^ p) v = -(p • difference (gamma G a) P x v) := by
  let X := difference (gamma G a) P x
  have he : (1 + X)^p = 1 := period P hx
  have aux (i : ℕ) (hi : a ≤ i) (hle : i ≤ a+p+1) :
      ∀ v ∈ level P i, (X^p) v = -(p • X v) := by
    induction hle using Nat.decreasingInduction with
    | self =>
      intro w hw
      rw [vanished P hw ht]
      simp
    | of_succ i hi' ih =>
      intro w hw
      have hz (u : Linear P) (hu : u ∈ level P (i+1)) : p • X u = 0 := by
        have hv : (X^p) u = 0 := vanished P (raise_pow P x u hu p)
          (le_bot_iff.mp ((gamma_anti G (show a+p+1 ≤ i+1+p by omega)).trans_eq ht))
        have h := ih (by omega) u hu
        rw [hv] at h
        exact neg_eq_zero.mp h.symm
      have hs (u : Linear P) (hu : u ∈ level P (i+1)) : X u ∈ level P (i+1) :=
        gamma_anti G (Nat.le_succ (i+1)) (raise P x u hu)
      obtain ⟨u,hu,eq⟩ := Kourovka1489.Power.binomial_action hp X (level P (i+1)) hs w
        (raise P x w hw)
      rw [he, sub_self, AddMonoid.End.zero_apply, map_nsmul, map_nsmul, hz u hu, add_zero] at eq
      exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans eq.symm)
  exact aux a le_rfl (by omega) v v.val.property

/-- On the next layer the p-th difference is zero. -/
theorem killed_next (hp : p.Prime) (ht : gamma G (a+p+1) = ⊥)
    {x : G} (hx : x^p ∈ Subgroup.center G) (v : Linear P) (hv : v ∈ level P (a+1)) :
    p • difference (gamma G a) P x v = 0 := by
  have h := difference_identity P hp ht hx v
  have hz := vanished P (raise_pow P x v hv p)
    (show gamma G (a+1+p) = ⊥ by rwa [show a+1+p = a+p+1 by omega])
  exact neg_eq_zero.mp (h.symm.trans hz)

end Kourovka1490.TailPower

import Kourovka1489.LongPowerCore
import Kourovka1489.LongPowerAdd

/-!
# An element with central p-power misses a transition

A class-two lower central section of length p^r terminating at a factor of
width at least two yields a zero transition for every x with central p^r-th
power. The intermediate factors must all have order p.
-/

namespace Kourovka1489.LongPower

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {p a i h j r : ℕ}

/-- Left commutation also advances the lower central series. -/
theorem comm_mem_next (x : G) {y : G} (hy : y ∈ gamma G i) :
    ⁅x,y⁆ ∈ gamma G (i+1) := by
  rw [← commutatorElement_inv]
  exact (gamma G (i+1)).inv_mem (Subgroup.commutator_mem_commutator hy (mem_top x))

/-- The correction to a commutator in class-two addition is one term
deeper than the commutator itself. -/
theorem difference_val (D : Subgroup G) [D.Normal] (P : ClassTwo D)
    (x : G) (v : Linear P) :
    ((difference D P x v).val : G) =
      ⁅x,(v.val : G)⁆ * ⁅⁅x,(v.val : G)⁆,(v.val : G)⁻¹⁆^P.k := by
  change D.subtype (conjugation D P x v - v).val = _
  rw [Linear.val_sub, map_mul, map_mul, map_pow, map_commutatorElement, map_inv]
  have e : D.subtype (conjugation D P x v).val = x * (v.val : G) * x⁻¹ := rfl
  rw [e]
  change x * (v.val : G) * x⁻¹ * (v.val : G)⁻¹ *
    ⁅x * (v.val : G) * x⁻¹,(v.val : G)⁻¹⁆^P.k = _
  have hc : ⁅x * (v.val : G) * x⁻¹,(v.val : G)⁻¹⁆ =
      ⁅⁅x,(v.val : G)⁆,(v.val : G)⁻¹⁆ := by
    simp only [commutatorElement_def]
    group
  exact congrArg (fun y : G => ⁅x,(v.val : G)⁆ * y^P.k) hc

theorem difference_mem (D : Subgroup G) [D.Normal] (P : ClassTwo D)
    (x : G) (v : Linear P) (hv : (v.val : G) ∈ gamma G i) :
    ((difference D P x v).val : G) ∈ gamma G (i+1) ∧
    (((difference D P x v).val : G) ∈ gamma G (i+2) ↔ ⁅x,(v.val : G)⁆ ∈ gamma G (i+2)) := by
  have hc := comm_mem_next x hv
  have hz : ⁅⁅x,(v.val : G)⁆,(v.val : G)⁻¹⁆ ∈ gamma G (i+2) :=
    Subgroup.commutator_mem_commutator hc (mem_top _)
  have ht := (gamma G (i+2)).pow_mem hz P.k
  rw [difference_val]
  exact ⟨(gamma G (i+1)).mul_mem hc (gamma_anti G (Nat.le_succ _) ht),
    (gamma G (i+2)).mul_mem_cancel_right ht⟩

variable [Finite G]

/-- Vanishing at one generator of a singleton layer implies vanishing
on the whole layer. -/
theorem transition_of_mem (hp : p.Prime) (hg : IsPGroup p G)
    (hi : width G p i = 1) (x : G) {y : G}
    (hy : y ∈ gamma G i) (hn : y ∉ gamma G (i+1)) (hc : ⁅x,y⁆ ∈ gamma G (i+2)) :
    ∀ z ∈ gamma G i, ⁅x,z⁆ ∈ gamma G (i+2) := by
  let f := QuotientGroup.mk' (gamma G (i+2))
  let H := (Subgroup.centralizer ({f x} : Set (G ⧸ gamma G (i+2)))).comap f
  have he (z : G) : z ∈ H ↔ ⁅x,z⁆ ∈ gamma G (i+2) := by
    change f z ∈ Subgroup.centralizer ({f x} : Set (G ⧸ gamma G (i+2))) ↔ _
    simp only [Subgroup.mem_centralizer_iff_commutator_eq_one, Set.mem_singleton_iff,
      forall_eq, ← map_commutatorElement]
    exact QuotientGroup.eq_one_iff _
  have hnext : gamma G (i+1) ≤ H := fun z hz => (he z).mpr (comm_mem_next x hz)
  have h := le_of_singleton hp hg hi H hnext hy hn ((he y).mpr hc)
  exact fun z hz => (he z).mp (h hz)

/-- A zero iterate forces a zero transition on a chain of singleton
layers. This includes the transition into the last, possibly wider, layer. -/
theorem transition_of_zero (hp : p.Prime) (hg : IsPGroup p G)
    (ha : a < Group.nilpotencyClass G) (hw : ∀ s < h, width G p (a+s) = 1)
    (P : ClassTwo (gamma G a)) (x : G) (hz : difference (gamma G a) P x ^ h = 0) :
    ∃ s < h, ∀ y ∈ gamma G (a+s), ⁅x,y⁆ ∈ gamma G (a+s+2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  have hstart : ∃ y ∈ gamma G a, y ∉ gamma G (a+1) := by
    by_contra! h
    exact (gamma_lt G ha).not_ge (fun y hy => h y hy)
  obtain ⟨y,hy,hn⟩ := hstart
  let v : Linear P := ⟨⟨y,hy⟩⟩
  let X := difference (gamma G a) P x
  by_contra hbad
  have aux (s : ℕ) (hs : s ≤ h) :
      (((X ^ s) v).val : G) ∈ gamma G (a+s) ∧
      (((X ^ s) v).val : G) ∉ gamma G (a+s+1) := by
    induction s with
    | zero =>
      rw [pow_zero]
      exact ⟨hy, hn⟩
    | succ s ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have ht := difference_mem (gamma G a) P x ((X ^ s) v) h₁
      rw [pow_succ']
      refine ⟨ht.1, fun hnew => hbad ⟨s, hs, ?_⟩⟩
      exact transition_of_mem hp hg (hw s hs) x h₁ h₂ (ht.2.mp hnew)
  have hh := (aux h le_rfl).2
  change X ^ h = 0 at hz
  rw [hz, AddMonoid.End.zero_apply] at hh
  exact hh (Subgroup.one_mem _)

omit [Finite G] in
/-- Construct the class-two structure on the actual subgroup and show
that the resulting difference operator is killed by the specified power. -/
theorem exists_difference_zero (hp : p.Prime) (ho : Odd p)
    (ht : gamma G (a+a+1+a+1) = ⊥) (he : ∀ z ∈ gamma G (a+1), z^p = 1)
    (x : G) (hx : x ^ (p ^ r) ∈ Subgroup.center G) :
    ∃ P : ClassTwo (gamma G a), difference (gamma G a) P x ^ (p ^ r) = 0 := by
  obtain ⟨k,hk⟩ := ho
  let D := gamma G a
  have hc (u v w : D) : Commute u ⁅v,w⁆ := by
    change u * ⁅v,w⁆ = ⁅v,w⁆ * u
    apply D.subtype_injective
    rw [map_mul, map_mul, map_commutatorElement]
    exact (commute_comm u.property v.property w.property ht).eq
  have hz (u v : D) : ⁅u,v⁆^(2*k+1) = 1 := by
    apply D.subtype_injective
    rw [← hk, map_pow, map_commutatorElement, map_one]
    exact he _ (Subgroup.commutator_mem_commutator u.property (mem_top _))
  let P : ClassTwo D := ⟨k,hc,hz⟩
  refine ⟨P, difference_pow D P hp x r ?_ hx⟩
  intro v
  apply Linear.ext
  rw [Linear.val_nsmul]
  apply D.subtype_injective
  rw [map_pow]
  exact he _ (difference_mem (i := a) D P x v v.val.property).1

/-- The backwards interval ending at the wide terminal layer contains
a zero transition for every element whose p^r-th power is central. -/
theorem exists_zero_transition (hp : p.Prime) (hg : IsPGroup p G) (ho : Odd p)
    (hj : Group.nilpotencyClass G = j) (hr : 1 ≤ r) (hlen : 3*p^r ≤ 2*j)
    (he : 2 ≤ width G p (j-1)) (hw : ∀ s < p^r, width G p (j-p^r-1+s) = 1)
    (x : G) (hx : x ^ (p ^ r) ∈ Subgroup.center G) :
    ∃ s < p^r, ∀ y ∈ gamma G (j-p^r-1+s), ⁅x,y⁆ ∈ gamma G (j-p^r-1+s+2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  let a := j-p^r-1
  let b := j-2
  have hodd := ho.pow (n := r)
  obtain ⟨m,hm⟩ := hodd
  have ho' : 2 < p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    omega
  have hpr : p ≤ p^r := by
    simpa only [pow_one] using (Nat.pow_le_pow_iff_right hp.one_lt).mpr hr
  have htop : gamma G (b+2) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  have hend : p < Nat.card (gamma G (b+1)) := by
    rw [factor_card G hp hg (b+1), show b+1+1 = b+2 by omega, htop, Subgroup.card_bot,
      mul_one, show b+1 = j-1 by omega]
    simpa only [pow_one] using
      (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (show 1 < width G p (j-1) from he)
  have hw' (i : ℕ) (hi : a ≤ i) (hb : i ≤ b) : width G p i = 1 := by
    have h := hw (i-a) (by omega)
    rwa [show j-p^r-1+(i-a) = i by omega] at h
  have hpower := exp_tail hp hg ho' (a := a) (b := b) (by omega) (by omega)
    (by omega) htop hend hw'
  have htriple : gamma G (a+a+1+a+1) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
  obtain ⟨P,hz⟩ := exists_difference_zero hp ho htriple hpower x hx
  exact transition_of_zero hp hg (a := a) (by omega) hw P x hz

end Kourovka1489.LongPower

import Kourovka1490.TailPower

/-! Centrality and multiplicativity of the p-th power map on the next term. -/

namespace Kourovka1490.TailPower

open Kourovka1489 Kourovka1489.LongPower Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {a p : ℕ}

structure PowerMap (G : Type u) [Group G] (p a : ℕ) : Prop where
  cent : ∀ w ∈ gamma G (a+1), w^p ∈ Subgroup.center G
  mul : ∀ x ∈ gamma G (a+1), ∀ y ∈ gamma G (a+1), (x*y)^p = x^p * y^p
  next : ∀ w ∈ gamma G (a+2), w^p = 1

/-- All generators with central p-th power commute with the powers on
the next layer. The class-two addition is equivariant for conjugation. -/
theorem central_power (P : ClassTwo (gamma G a)) (hp : p.Prime)
    (ht : gamma G (a+p+1) = ⊥)
    (hgen : Subgroup.closure {g : G | g^p ∈ Subgroup.center G} = ⊤)
    {w : G} (hw : w ∈ gamma G (a+1)) :
    w^p ∈ Subgroup.center G := by
  let v : Linear P := ⟨⟨w,gamma_anti G (Nat.le_succ a) hw⟩⟩
  have hs : Subgroup.closure {g : G | g^p ∈ Subgroup.center G} ≤
      Subgroup.centralizer ({w^p} : Set G) := by
    rw [Subgroup.closure_le]
    intro g hg
    have he := killed_next P hp ht (x := g) hg v hw
    rw [← map_nsmul] at he
    have hc : conjugation (gamma G a) P g (p • v) = p • v :=
      sub_eq_zero.mp he
    have e := congrArg (fun t : Linear P => (t.val : G)) hc
    change (MulAut.conjNormal (H := gamma G a) g (p • v).val : G) =
      ((p • v).val : G) at e
    rw [MulAut.conjNormal_apply, Linear.val_nsmul, Subgroup.coe_pow] at e
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp e)
  rw [hgen] at hs
  exact Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (hs (mem_top g))

theorem power_map (P : ClassTwo (gamma G a)) (hp : p.Prime) (ho : 2 < p)
    (ht : gamma G (a+p+1) = ⊥) (hc : a+p+1 ≤ a+a+1+a+1)
    (hgen : Subgroup.closure {g : G | g^p ∈ Subgroup.center G} = ⊤) :
    PowerMap G p a := by
  have hcent : ∀ w ∈ gamma G (a+1), w^p ∈ Subgroup.center G :=
    fun _ hw => central_power P hp ht hgen hw
  have hbot : gamma G (a+1+(a+1)+1+(a+1)+1) = ⊥ :=
    le_bot_iff.mp ((gamma_anti G (show a+p+1 ≤ a+1+(a+1)+1+(a+1)+1 by omega)).trans_eq ht)
  have hm : ∀ x ∈ gamma G (a+1), ∀ y ∈ gamma G (a+1), (x*y)^p = x^p * y^p := by
    intro x hx y hy
    have h₁ := commute_comm hx hy hx hbot
    have h₂ := commute_comm hy hy hx hbot
    have h₃ : Commute (y^p) x := (Subgroup.mem_center_iff.mp (hcent y hy) x).symm
    have he : ⁅y,x⁆^p = 1 := by rw [h₂.commutatorElement_pow_left, h₃.commutator_eq]
    obtain ⟨k,hk⟩ := hp.dvd_choose_self (k := 2) (by decide) ho
    rw [PCentral.mul_pow_class_two h₁ h₂, hk, pow_mul, he, one_pow, one_mul]
  refine ⟨hcent,hm,?_⟩
  apply pow_trivial_of_central (D := gamma G (a+1)) hm
  exact (PCentral.pPowers_le_iff p).mpr hcent

/-- The p-th power map cannot distinguish different representatives of
a coset in the next lower central factor. -/
theorem PowerMap.same (M : PowerMap G p a) {u v : G} (hu : u ∈ gamma G (a+1))
    (hv : v ∈ gamma G (a+2)) : (u*v)^p = u^p := by
  rw [M.mul u hu v (gamma_anti G (Nat.le_succ (a+1)) hv), M.next _ hv, mul_one]

end Kourovka1490.TailPower

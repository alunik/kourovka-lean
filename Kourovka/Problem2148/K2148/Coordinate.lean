import K2148.Metric
import Mathlib.GroupTheory.Transfer

/-! A real coordinate normalized on a central cyclic subgroup of finite index. -/

namespace K2148
open Subgroup
open scoped IsMulCommutative
noncomputable section
variable {G : Type} [Group G] {H : Subgroup G} {h : G}

structure Coordinate (H : Subgroup G) (h : G) (t : G → ℝ) : Prop where
  add : ∀ x ∈ H, ∀ y ∈ H, t (x*y) = t x + t y
  power : ∀ i : ℤ, t (h ^ i) = (i : ℝ)

theorem coordinate_exists (hh : h ∈ H) (hi : Function.Injective (fun i : ℤ => h ^ i))
    (hc : ∀ x ∈ H, Commute h x) [FiniteIndex (zpowers (⟨h,hh⟩ : H))] :
    ∃ t, Coordinate H h t := by
  classical
  let u : H := ⟨h,hh⟩
  let J := zpowers u
  let T : H →* J := MonoidHom.transfer (MonoidHom.id (zpowers u))
  have hu (j : ℤ) : (T (u ^ j) : H) = (u ^ j) ^ J.index := by
    have he (k : ℕ) (x : H) (_ : x⁻¹ * (u ^ j) ^ k * x ∈ J) :
        x⁻¹ * (u ^ j) ^ k * x = (u ^ j) ^ k := by
      have hm : Commute u x := Subtype.ext (hc x x.property).eq
      rw [mul_assoc, ((hm.zpow_left j).pow_left k).eq, inv_mul_cancel_left]
    exact congrArg Subtype.val (MonoidHom.transfer_eq_pow (MonoidHom.id (zpowers u)) (u^j) he)
  have hex (x : H) : ∃ i : ℤ, u ^ i = (T x : H) := mem_zpowers_iff.mp (T x).property
  choose e he using hex
  have hinj : Function.Injective (fun i : ℤ => u ^ i) := by
    intro i j h
    exact hi (congrArg (fun z : H => (z : G)) h)
  let t := fun x : G => if hx : x ∈ H then (e ⟨x,hx⟩ : ℝ) / (J.index : ℝ) else 0
  refine ⟨t, ?_, ?_⟩
  · intro x hx y hy
    have hadd (a b : H) : e (a*b) = e a + e b := by
      apply hinj
      simp only [zpow_add, he, map_mul, Subgroup.coe_mul]
    simp only [t, dite_eq_left hx, dite_eq_left hy, dite_eq_left (H.mul_mem hx hy)]
    rw [show (⟨x*y,_⟩ : H) = ⟨x,hx⟩ * ⟨y,hy⟩ from rfl, hadd, Int.cast_add, add_div]
  · intro i
    have hpow : e (u ^ i) = i * (J.index : ℤ) := by
      apply hinj
      simp only [he, hu, zpow_mul, zpow_natCast]
    have hz : (J.index : ℝ) ≠ 0 := by exact_mod_cast J.index_ne_zero
    simp only [t, dite_eq_left (H.zpow_mem hh i)]
    change (e (u ^ i) : ℝ) / (J.index : ℝ) = (i : ℝ)
    rw [hpow, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hz]

end
end K2148

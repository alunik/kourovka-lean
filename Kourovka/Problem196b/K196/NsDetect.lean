import K196.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Integer coordinates vanish on the lower near Frattini subgroup

A nonzero integer generates a subgroup of finite index. Thus an integral
character of a finite-index subgroup kills all lower near Frattini elements
of the ambient group that are in its domain.
-/

namespace K196.Ns

open Subgroup

variable {G Q : Type*} [Group G] [Group Q]

lemma detect {K : Subgroup G} [K.FiniteIndex] (χ : K →* Multiplicative ℤ)
    (x : K) (hx : x.val ∈ lower G) : (χ x).toAdd = 0 := by
  by_contra hne
  have hi : (zpowers (χ x)).FiniteIndex := by
    change (AddSubgroup.zmultiples (χ x).toAdd).toSubgroup.FiniteIndex
    rw [AddSubgroup.finiteIndex_toSubgroup_iff, AddSubgroup.finiteIndex_iff,
      Int.index_zmultiples, Ne, Int.natAbs_eq_zero]
    exact hne
  have hj : (χ.ker ⊔ zpowers x).FiniteIndex := by
    rw [sup_comm, ← comap_map_eq, MonoidHom.map_zpowers]
    infer_instance
  have hk : (χ.ker.map K.subtype).FiniteIndex := by
    apply mem_lower.mp hx
    change (χ.ker.map K.subtype ⊔ zpowers (K.subtype x)).FiniteIndex
    rw [← MonoidHom.map_zpowers, ← Subgroup.map_sup, finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero hj.index_ne_zero (index_ne_zero (H := K))
  rw [finiteIndex_iff, index_map_subtype] at hk
  have hk' : χ.ker.index ≠ 0 := fun h => hk (by rw [h, zero_mul])
  obtain ⟨n, hn, _, hp⟩ := χ.ker.exists_pow_mem_of_index_ne_zero hk' x
  have he : χ x ^ n = 1 := by rw [← map_pow]; exact hp
  have hz : (n : ℤ) * (χ x).toAdd = 0 := by
    rw [← nsmul_eq_mul]
    exact congrArg Multiplicative.toAdd he
  rcases mul_eq_zero.mp hz with h | h
  · exact hn.ne' (Int.natCast_eq_zero.mp h)
  · exact hne h

/-- Each coordinate of a cocycle restricts to a character on the kernel. -/
theorem cocycle_kills [Finite Q] (π : G →* Q) (c : G → Q → ℤ)
    (hc : ∀ g h q, c (g*h) q = c g q + c h (q * π g))
    (k : G) (hk : π k = 1) (hn : k ∈ lower G) (q : Q) : c k q = 0 := by
  have hzero := hc 1 1 q
  rw [one_mul, map_one, mul_one] at hzero
  have h0 : c 1 q = 0 := add_left_cancel (hzero.symm.trans (add_zero _).symm)
  let χ : π.ker →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (c x.val q)
      map_one' := congrArg Multiplicative.ofAdd h0
      map_mul' := by
        intro a b
        have ha : π a.val = 1 := a.property
        change c (a.val * b.val) q = c a.val q + c b.val q
        rw [hc, ha, mul_one] }
  exact detect χ ⟨k, hk⟩ hn

/-- The commutator lies in the intersection, so the kernel coefficients are
invariant under the image of the lower near Frattini subgroup. -/
theorem cocycle_fixed [Finite Q] (π : G →* Q) (c : G → Q → ℤ)
    (hc : ∀ g h q, c (g*h) q = c g q + c h (q * π g))
    (k : G) (hk : π k = 1) (q : Q) (x : Q) (hx : x ∈ (lower G).map π) :
    c k (q * x) = c k q := by
  obtain ⟨a, ha, rfl⟩ := hx
  let y := a * k * (k * a)⁻¹
  have hy : π y = 1 := by
    simp [y, map_mul, hk]
  have hn : y ∈ lower G := by
    rw [show y = a * (k * a⁻¹ * k⁻¹) by simp only [y, mul_inv_rev, mul_assoc]]
    exact (lower G).mul_mem ha (lower_normal.conj_mem _ ((lower G).inv_mem ha) k)
  have he : c (a*k) q = c (k*a) q := by
    calc
      c (a*k) q = c (y * (k*a)) q := by rw [show y * (k*a) = a*k from inv_mul_cancel_right _ _]
      _ = c (k*a) q := by rw [hc, hy, mul_one, cocycle_kills π c hc y hy hn, zero_add]
  rw [hc, hc, hk, mul_one, add_comm (c k q)] at he
  exact add_left_cancel he

end K196.Ns

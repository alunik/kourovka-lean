import Kourovka1489.JZSectionDepth
import Kourovka1489.PrefixFusion

/-!
# Commutator maps of lower central factors

For a fixed representative of degree i+1, bracketing with elements of
degree j+1 gives a homomorphism onto a subgroup of the layer of degree
i+j+2. Widths are logarithms of the group indices.
-/

namespace Kourovka1489.Adjacent

open Subgroup
open scoped commutatorElement

universe u

variable (G : Type u) [Group G] {p i j k : ℕ}

theorem comm_mem (h : i+j+1 = k) {x y : G}
    (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) :
    ⁅x,y⁆ ∈ gamma G k := h ▸ Power.gamma_comm G i j
      (Subgroup.commutator_mem_commutator hx hy)

/-- Fixing the first entry gives a homomorphism on the second subgroup. -/
def bracket (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i) : gamma G j →* layer G k where
  toFun y := ⟨QuotientGroup.mk' (gamma G (k+1)) ⁅x,(y : G)⁆,
    (mk_mem_layer_iff G k _).mpr (comm_mem G h hx y.property)⟩
  map_one' := by
    apply Subtype.ext
    change QuotientGroup.mk' (gamma G (k+1)) ⁅x,(1 : G)⁆ = 1
    rw [commutatorElement_one_right, map_one]
  map_mul' u v := by
    apply Subtype.ext
    let q := QuotientGroup.mk' (gamma G (k+1))
    change q ⁅x,(u : G) * (v : G)⁆ = q ⁅x,(u : G)⁆ * q ⁅x,(v : G)⁆
    have hc : q ⁅x,(v : G)⁆ ∈ Subgroup.center («prefix» G (k+1)) :=
      layer_central G k ((mk_mem_layer_iff G k _).mpr (comm_mem G h hx v.property))
    rw [commutatorElement_mul_right_eq_mul_conj, map_mul, map_mul, map_mul, map_inv,
      mul_assoc _ (q u.val), Subgroup.mem_center_iff.mp hc, ← mul_assoc, mul_inv_cancel_right]

theorem mem_ker_bracket (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i) (y : gamma G j) :
    y ∈ (bracket G h hx).ker ↔ ⁅x,(y : G)⁆ ∈ gamma G (k+1) := by
  rw [MonoidHom.mem_ker]
  change bracket G h hx y = (1 : layer G k) ↔ _
  rw [← Subtype.coe_inj]
  exact QuotientGroup.eq_one_iff _

theorem next_le_ker (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i) :
    (gamma G (j+1)).subgroupOf (gamma G j) ≤ (bracket G h hx).ker := by
  intro y hy
  rw [mem_ker_bracket]
  exact comm_mem G (j := j+1) (by omega) hx hy

variable [Finite G]

theorem next_index (hp : p.Prime) (hg : IsPGroup p G) (j : ℕ) :
    ((gamma G (j+1)).subgroupOf (gamma G j)).index = p ^ width G p j := by
  change (gamma G (j+1)).relIndex (gamma G j) = _
  rw [← layer_card G hp hg j]
  exact JZSection.relIndex_eq_card_map _ _

theorem bracket_width (hp : p.Prime) (hg : IsPGroup p G)
    (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i)
    (hs : Function.Surjective (bracket G h hx)) : width G p k ≤ width G p j := by
  have hl := Subgroup.index_antitone (next_le_ker G h hx)
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
    layer_card G hp hg, next_index G hp hg, Nat.pow_le_pow_iff_right hp.one_lt] at hl
  exact hl

/-- A surjective bracket between factors with source at most as large
as the target has kernel precisely the next subgroup. -/
theorem mem_next_of_comm (hp : p.Prime) (hg : IsPGroup p G)
    (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i)
    (hs : Function.Surjective (bracket G h hx)) (hw : width G p j ≤ width G p k)
    {y : G} (hy : y ∈ gamma G j) (hc : ⁅x,y⁆ ∈ gamma G (k+1)) :
    y ∈ gamma G (j+1) := by
  have hk := Subgroup.eq_of_index_dvd_index (next_le_ker G h hx) (by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
      layer_card G hp hg, next_index G hp hg]
    exact pow_dvd_pow _ hw)
  have hm := (mem_ker_bracket G h hx ⟨y,hy⟩).mpr hc
  rw [← hk] at hm
  exact hm

/-- Conversely, injectivity on layers bounds the source width by the target width. -/
theorem width_le_of_bracket (hp : p.Prime) (hg : IsPGroup p G)
    (h : i+j+1 = k) {x : G} (hx : x ∈ gamma G i)
    (hk : ∀ y ∈ gamma G j, ⁅x,y⁆ ∈ gamma G (k+1) → y ∈ gamma G (j+1)) :
    width G p j ≤ width G p k := by
  have hle : (bracket G h hx).ker ≤ (gamma G (j+1)).subgroupOf (gamma G j) :=
    fun y hy => hk _ y.property ((mem_ker_bracket G h hx y).mp hy)
  have hl := Subgroup.index_antitone hle
  rw [Subgroup.index_ker, next_index G hp hg] at hl
  have hh := hl.trans (Subgroup.card_le_of_le (show (bracket G h hx).range ≤ ⊤ from le_top))
  rwa [Subgroup.card_top, layer_card G hp hg, Nat.pow_le_pow_iff_right hp.one_lt] at hh

end Kourovka1489.Adjacent

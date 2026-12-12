import Kourovka1489.Fusion
import Kourovka1489.Factors

/-!
# The central extension between successive lower central quotients

The index `i` in this file labels the step from `«prefix» G i` to `«prefix» G (i+1)`.
The equality case of the class number estimate gives commutators in the original
group modulo `gamma G (i+1)`.
-/

namespace Kourovka1489

open scoped commutatorElement

universe u

variable (G : Type u) [Group G]

/-- Quotienting by the last layer recovers the preceding lower central quotient. -/
def prefixQuotEquiv (i : ℕ) : («prefix» G (i+1) ⧸ layer G i) ≃* «prefix» G i :=
  QuotientGroup.quotientQuotientEquivQuotient (gamma G (i+1)) (gamma G i)
    (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i))

@[simp] theorem prefixQuotEquiv_mk (i : ℕ) (x : G) :
    prefixQuotEquiv G i (QuotientGroup.mk' (layer G i)
      (QuotientGroup.mk' (gamma G (i+1)) x)) = QuotientGroup.mk' (gamma G i) x := rfl

@[simp] theorem mk_mem_layer_iff (i : ℕ) (x : G) :
    QuotientGroup.mk' (gamma G (i+1)) x ∈ layer G i ↔ x ∈ gamma G i := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hyx : y⁻¹ * x ∈ gamma G (i+1) := QuotientGroup.eq.mp he
    have hle : gamma G (i+1) ≤ gamma G i :=
      Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)
    simpa only [mul_inv_cancel_left] using (gamma G i).mul_mem hy (hle hyx)
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem mk_comm_mem_layer {i : ℕ} {x : G} (hx : x ∈ gamma G i) (g : G) :
    ⁅QuotientGroup.mk' (gamma G (i+1+1)) x, QuotientGroup.mk' (gamma G (i+1+1)) g⁆ ∈
      layer G (i+1) := by
  rw [← map_commutatorElement, mk_mem_layer_iff]
  exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g)

/-- Bracketing with the chosen element gives a homomorphism into the next layer. -/
def layerBracket {i : ℕ} {x : G} (hx : x ∈ gamma G i) : G →* layer G (i+1) where
  toFun g := ⟨_, mk_comm_mem_layer G hx g⟩
  map_one' := by
    apply Subtype.ext
    let f := QuotientGroup.mk' (gamma G (i+1+1))
    change ⁅f x, f 1⁆ = 1
    rw [map_one, commutatorElement_one_right]
  map_mul' a b := by
    apply Subtype.ext
    let f := QuotientGroup.mk' (gamma G (i+1+1))
    change ⁅f x, f (a * b)⁆ = ⁅f x, f a⁆ * ⁅f x, f b⁆
    have hc : ⁅f x, f b⁆ ∈ Subgroup.center («prefix» G (i+1+1)) :=
      layer_central G (i+1) (mk_comm_mem_layer G hx b)
    rw [map_mul, commutatorElement_mul_right_eq_mul_conj, mul_assoc _ (f a) _,
      Subgroup.mem_center_iff.mp hc (f a), ← mul_assoc, mul_inv_cancel_right]

variable [Finite G] {p : ℕ}

theorem prefix_quot_class_count (i : ℕ) :
    Nat.card (ConjClasses («prefix» G (i+1) ⧸ layer G i)) =
      Nat.card (ConjClasses («prefix» G i)) := by
  let e := prefixQuotEquiv G i
  apply Nat.le_antisymm
  · exact Nat.card_le_card_of_surjective (ConjClasses.map e.symm.toMonoidHom)
      (ConjClasses.map_surjective e.symm.surjective)
  · exact Nat.card_le_card_of_surjective (ConjClasses.map e.toMonoidHom)
      (ConjClasses.map_surjective e.surjective)

/-- Passing to the next prefix adds at least one class per nonidentity layer element. -/
theorem prefix_class_step (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    Nat.card (ConjClasses («prefix» G i)) + p ^ width G p i - 1 ≤
      Nat.card (ConjClasses («prefix» G (i+1))) := by
  have h := Fusion.class_count_ge (layer G i) (layer_central G i)
  rwa [prefix_quot_class_count G i, layer_card G hp hG i] at h

/-- A step of width one has the exact increment given by the number of split classes. -/
theorem prefix_class_step_prime (hp : p.Prime) (hG : IsPGroup p G)
    {i : ℕ} (hi : width G p i = 1) :
    Nat.card (ConjClasses («prefix» G (i+1))) = Nat.card (ConjClasses («prefix» G i)) +
      (p - 1) * Fusion.splitCount (layer G i) p := by
  have hc : Nat.card (layer G i) = p := by rw [layer_card G hp hG i, hi, pow_one]
  have h := Fusion.class_count_prime (layer G i) (layer_central G i) hp hc
  rwa [prefix_quot_class_count G i] at h

section Equality

variable (hp : p.Prime) (hG : IsPGroup p G) {i : ℕ}
  (he : Nat.card (ConjClasses («prefix» G (i+1))) =
    Nat.card (ConjClasses («prefix» G i)) + p ^ width G p i - 1)
include hp hG he

private theorem prefix_layer_eq :
    Nat.card (ConjClasses («prefix» G (i+1))) =
      Nat.card (ConjClasses («prefix» G (i+1) ⧸ layer G i)) + Nat.card (layer G i) - 1 := by
  rwa [prefix_quot_class_count G i, layer_card G hp hG i]

theorem prefix_fusion {x z : «prefix» G (i+1)} (hx : x ∉ layer G i) (hz : z ∈ layer G i) :
    IsConj x (x * z) :=
  Fusion.isConj_mul_of_eq (layer G i) (layer_central G i)
    (prefix_layer_eq G hp hG he) hx hz

theorem prefix_commutator {x z : «prefix» G (i+1)} (hx : x ∉ layer G i)
    (hz : z ∈ layer G i) : ∃ g : «prefix» G (i+1), ⁅x, g⁆ = z :=
  Fusion.exists_commutator_of_eq (layer G i) (layer_central G i)
    (prefix_layer_eq G hp hG he) hx hz

theorem prefix_center_of_eq (hi : 0 < width G p i) :
    Subgroup.center («prefix» G (i+1)) = layer G i := by
  apply Fusion.center_eq_of_eq (layer G i) (layer_central G i) _ (prefix_layer_eq G hp hG he)
  rw [layer_card G hp hG i]
  exact one_lt_pow₀ hp.one_lt hi.ne'

/-- In particular a chosen nonzero vector of the preceding layer brackets onto
the entire next layer. The statement here also covers shallower representatives. -/
theorem prefix_commutator_mod {x z : G} (hx : x ∉ gamma G i) (hz : z ∈ gamma G i) :
    ∃ g : G, ⁅x, g⁆ / z ∈ gamma G (i+1) := by
  obtain ⟨y, hy⟩ := prefix_commutator G hp hG he
    (mt (mk_mem_layer_iff G i x).mp hx) ((mk_mem_layer_iff G i z).mpr hz)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (gamma G (i+1)) y
  refine ⟨g, QuotientGroup.eq_iff_div_mem.mp ?_⟩
  change QuotientGroup.mk' (gamma G (i+1)) ⁅x, g⁆ = QuotientGroup.mk' (gamma G (i+1)) z
  rw [map_commutatorElement, hy]

end Equality

/-- In the equality case every nonzero element of the preceding layer gives a
surjective commutator homomorphism to the next layer. -/
theorem layerBracket_surjective (hp : p.Prime) (hG : IsPGroup p G) {i : ℕ}
    (he : Nat.card (ConjClasses («prefix» G (i+1+1))) =
      Nat.card (ConjClasses («prefix» G (i+1))) + p ^ width G p (i+1) - 1)
    {x : G} (hx : x ∈ gamma G i) (hn : x ∉ gamma G (i+1)) :
    Function.Surjective (layerBracket G hx) := by
  intro z
  obtain ⟨y, hy⟩ := prefix_commutator G hp hG he
    (mt (mk_mem_layer_iff G (i+1) x).mp hn) z.property
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (gamma G (i+1+1)) y
  exact ⟨g, Subtype.ext hy⟩

end Kourovka1489

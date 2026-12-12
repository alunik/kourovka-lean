import Kourovka1489.PairChoice
import Kourovka1489.PrefixFusion

/-!
# Powers in quotients before a double

For a group with at most K p³ classes, at most a fraction K/p of all
centralizers have order greater than p³. If the central layer killed by
a quotient has order at least p², every other element has p-th power
trivial in that quotient. The bound on the exceptional fraction passes
down by equal fiber sizes.
-/

namespace Kourovka1490.Count

open Kourovka1489

universe u v

variable {G : Type u} [Group G] [Finite G]
variable {H : Type v} [Group H] [Finite H] {p K i r : ℕ}

omit [Finite H] in
/-- Every image point in the exceptional set has an entire kernel coset
of exceptional lifts. -/
theorem small_of_preimage (f : G →* H) (hs : Function.Surjective f)
    (U : Set H) (h : Pair.Small p K (f ⁻¹' U)) : Pair.Small p K U := by
  obtain ⟨s, hr⟩ := Function.surjective_iff_hasRightInverse.mp hs
  let lift : U × f.ker → (f ⁻¹' U : Set G) := fun z =>
    ⟨s z.1.val * z.2.val, by
      change f (s z.1.val * z.2.val) ∈ U
      rw [map_mul, hr z.1.val, MonoidHom.mem_ker.mp z.2.property, mul_one]
      exact z.1.property⟩
  have recover (z : U × f.ker) : f (lift z).val = z.1.val := by
    change f (s z.1.val * z.2.val) = _
    rw [map_mul, hr z.1.val, MonoidHom.mem_ker.mp z.2.property, mul_one]
  have inj : Function.Injective lift := by
    intro z w he
    have h₁ : z.1.val = w.1.val := by rw [← recover z, he, recover]
    refine Prod.ext (Subtype.ext h₁) (Subtype.ext ?_)
    have he' : s z.1.val * z.2.val = s w.1.val * w.2.val := congrArg Subtype.val he
    rw [h₁] at he'
    exact mul_left_cancel he'
  have hi := Nat.card_le_card_of_injective lift inj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hi
  have hc := f.ker.index_mul_card
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top] at hc
  unfold Pair.Small at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := f.ker))
  rw [mul_right_comm U.ncard p, mul_assoc K, hc]
  exact (Nat.mul_le_mul_right _ hi).trans h

/-- The strict density threshold needed by the obstruction at degree p. -/
theorem large_of_small_compl (hK : K+2 < p) (P : H → Prop)
    (h : Pair.Small p K {x | ¬ P x}) :
    2 * Nat.card H < p * Nat.card {x : H // P x} := by
  classical
  have he : Nat.card {x : H // P x} + Nat.card {x : H // ¬ P x} = Nat.card H := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl P)
  unfold Pair.Small at h
  rw [← Nat.card_coe_set_eq, mul_comm _ p] at h
  change p * Nat.card {x : H // ¬ P x} ≤ K * Nat.card H at h
  have hlt := Nat.mul_lt_mul_of_pos_right hK (Nat.card_pos (α := H))
  rw [add_mul] at hlt
  have hm := congrArg (p * ·) he
  rw [mul_add] at hm
  omega

/-- A general surjective image killing a central subgroup of size at
least p² contains more than two p-th roots of unity per p elements. -/
theorem quotient_density (hp : p.Prime) (hg : IsPGroup p G)
    (hk : Nat.card (ConjClasses G) ≤ K*p^3) (hK : K+2 < p)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (hn : p^2 ≤ Nat.card N) (f : G →* H) (hs : Function.Surjective f)
    (hker : N ≤ f.ker) :
    2 * Nat.card H < p * Nat.card {x : H // x^p = 1} := by
  apply large_of_small_compl hK (fun x : H => x^p = 1)
  apply small_of_preimage f hs
  have hbad : f ⁻¹' {x : H | ¬ x^p = 1} ⊆
      {x : G | p^3 < Nat.card (Subgroup.centralizer {x})} := by
    intro x hx
    change ¬ (f x)^p = 1 at hx
    change p^3 < Nat.card (Subgroup.centralizer {x})
    by_contra! hc
    have hle : N ≤ Subgroup.centralizer ({x} : Set G) := fun y hy =>
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp (hN hy) x).symm
    have hpow := Power.pow_mem_of_centralizer hp hg N x 1 hle
      (hc.trans (by rw [pow_succ p 2, pow_one]; exact Nat.mul_le_mul_right _ hn))
    rw [pow_one] at hpow
    apply hx
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (hker hpow)
  exact (Nat.mul_le_mul_right _ (Set.ncard_le_ncard hbad)).trans
    (Pair.centralizers hp hg hk)

/-- The density bound implies generation by elements of order dividing p. -/
theorem powers_generate (hp : p.Prime) (hg : IsPGroup p H)
    (hd : 2 * Nat.card H < p * Nat.card {x : H // x^p = 1}) :
    Subgroup.closure {x : H | x^p = 1} = ⊤ := by
  by_contra hn
  let U : Set H := {x : H | x^p = 1}
  have hs : U ⊆ (Subgroup.closure U : Set H) := Subgroup.subset_closure
  have h := (Nat.mul_le_mul_right p (Set.ncard_le_ncard hs)).trans
    (Pair.subgroup hp hg (Subgroup.closure U) hn)
  rw [← Nat.card_coe_set_eq, mul_comm _ p, one_mul] at h
  change p * Nat.card {x : H // x^p = 1} ≤ Nat.card H at h
  omega

omit [Finite H] in
/-- The same inequality in the finite-set convention for counting lines. -/
theorem density_filter [Fintype H] [DecidableEq H]
    (hd : 2 * Nat.card H < p * Nat.card {x : H // x^p = 1}) :
    2 * Fintype.card H < p * (Finset.univ.filter (fun x : H => x^p = 1)).card := by
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hd

variable (G)

/-- The image in any earlier lower central quotient, including the
quotient of class at most p+1 when the second double is later. -/
theorem prefix_density (hp : p.Prime) (hg : IsPGroup p G)
    (hk : Nat.card (ConjClasses («prefix» G r)) ≤ K*p^3) (hK : K+2 < p)
    (hr : i < r) (hw : width G p (r-1) = 2) :
    2 * Nat.card («prefix» G i) <
      p * Nat.card {x : «prefix» G i // x^p = 1} := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hti : i ≤ t := by omega
  let f : «prefix» G (t+1) →* «prefix» G i :=
    QuotientGroup.map (gamma G (t+1)) (gamma G i) (MonoidHom.id _)
      (Subgroup.lowerCentralSeries_antitone _ (show i ≤ t+1 by omega))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (gamma G i) x
    exact ⟨QuotientGroup.mk' (gamma G (t+1)) y, rfl⟩
  have hker : layer G t ≤ f.ker := by
    rintro x ⟨y,hy,rfl⟩
    exact (QuotientGroup.eq_one_iff (N := gamma G i) y).mpr
      (Subgroup.lowerCentralSeries_antitone _ hti hy)
  have hn : p^2 ≤ Nat.card (layer G t) := by
    change width G p t = 2 at hw
    rw [layer_card G hp hg, hw]
  exact quotient_density hp (hg.to_quotient (gamma G (t+1))) hk hK
    (layer G t) (layer_central G t) hn f hs hker

end Kourovka1490.Count

import Kourovka1489.JZSectionDepth
import Kourovka1489.PCentralPower

/-!
# Powers through a sequence of lower central factors of order p

The lower central terms in this file are numbered from zero. The arguments
use the ordinary group law, including for the class-two power calculation.
-/

namespace Kourovka1489.LongPower

open Subgroup PCentral
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {p a b i : ℕ}

theorem gamma_anti (G : Type u) [Group G] : Antitone (gamma G) :=
  Subgroup.lowerCentralSeries_antitone _

section Counting

variable [Finite G]

theorem singleton_index (hp : p.Prime) (hg : IsPGroup p G)
    (hi : width G p i = 1) : (gamma G (i+1)).relIndex (gamma G i) = p := by
  have e := Subgroup.relIndex_mul_card (gamma G (i+1)) (gamma G i)
  rw [inf_eq_left.mpr (gamma_anti G (Nat.le_succ i)), factor_card G hp hg i,
    hi, pow_one] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos e

/-- A single nonzero element generates a factor of order p. -/
theorem le_of_singleton (hp : p.Prime) (hg : IsPGroup p G)
    (hi : width G p i = 1) (H : Subgroup G) (hh : gamma G (i+1) ≤ H)
    {y : G} (hy : y ∈ gamma G i) (hn : y ∉ gamma G (i+1)) (hm : y ∈ H) :
    gamma G i ≤ H := by
  have hlt : gamma G (i+1) < gamma G i ⊓ H :=
    lt_of_le_not_ge (le_inf (gamma_anti G (Nat.le_succ i)) hh)
      (fun h => hn (h (show y ∈ gamma G i ⊓ H from ⟨hy, hm⟩)))
  have hcard := Power.subgroup_step hp hg hlt
  by_contra bad
  have hs : gamma G i ⊓ H < gamma G i :=
    lt_of_le_not_ge inf_le_left (fun h => bad (h.trans inf_le_right))
  have hc := Subgroup.card_lt_of_lt hs
  rw [factor_card G hp hg i, hi, pow_one, mul_comm] at hc
  exact hc.not_ge hcard

/-- If a normal subgroup fails to contain the last singleton term, it
is contained in the following term throughout the singleton interval. -/
theorem normal_tail (hp : p.Prime) (hg : IsPGroup p G)
    (hw : ∀ i, a ≤ i → i ≤ b → width G p i = 1) (hab : a ≤ b)
    (H : Subgroup G) [H.Normal] (ha : H ≤ gamma G a) (hb : ¬gamma G b ≤ H) :
    H ≤ gamma G (b+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  have aux (k : ℕ) (hk : k ≤ b+1-a) : H ≤ gamma G (a+k) := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      have prev := ih (by omega)
      have hle : a+k ≤ b := by omega
      intro y hy
      by_contra hn
      apply hb
      apply (gamma_anti G hle).trans
      apply JZSection.le_of_le_sup_commutator
      exact le_of_singleton hp hg (hw (a+k) (by omega) hle)
        _ le_sup_right (prev hy) hn ((le_sup_left : H ≤ H ⊔ gamma G (a+k+1)) hy)
  simpa only [Nat.add_sub_of_le (show a ≤ b+1 by omega)] using aux (b+1-a) le_rfl

end Counting

/-- The commutator identities for a homomorphic p-th power map hold
also when the conjugating element is in the ambient group. -/
theorem pow_comm {D : Subgroup G} [hD : D.Normal]
    (hm : ∀ u ∈ D, ∀ v ∈ D, (u*v)^p = u^p * v^p)
    {u : G} (hu : u ∈ D) (v : G) : ⁅u, v⁆^p = ⁅u^p, v⁆ := by
  have e : ⁅u,v⁆ = u * (v * u⁻¹ * v⁻¹) := by
    simp only [commutatorElement_def, mul_assoc]
  rw [e, hm _ hu _ (hD.conj_mem _ (D.inv_mem hu) v), conj_pow, inv_pow]
  simp only [commutatorElement_def, mul_assoc]

/-- If the homomorphic power map on D is central valued, the next
lower central term has exponent dividing p. -/
theorem pow_trivial_of_central {D : Subgroup G} [D.Normal]
    (hm : ∀ u ∈ D, ∀ v ∈ D, (u*v)^p = u^p * v^p)
    (hc : pPowers p D ≤ Subgroup.center G) :
    ∀ z ∈ ⁅D, (⊤ : Subgroup G)⁆, z^p = 1 := by
  let f : D →* G :=
    { toFun := fun u => u.val ^ p
      map_one' := one_pow p
      map_mul' := fun u v => hm _ u.property _ v.property }
  have hk : ⁅D, (⊤ : Subgroup G)⁆ ≤ f.ker.map D.subtype := by
    apply Subgroup.commutator_le.mpr
    intro u hu v _
    have hu' : ⁅u, v⁆ ∈ D :=
      Subgroup.commutator_le_left D ⊤ (Subgroup.commutator_mem_commutator hu (mem_top v))
    refine ⟨⟨_, hu'⟩, ?_, rfl⟩
    change ⁅u,v⁆^p = 1
    rw [pow_comm hm hu, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hc (pow_mem_pPowers p hu)) v).symm
  intro z hz
  obtain ⟨u, hu, rfl⟩ := hk hz
  exact hu

/-- The power subgroup has order at most p when the next term is
killed and the current factor has order p. -/
theorem card_pow_le [Finite G] (hp : p.Prime) (hg : IsPGroup p G)
    (hi : width G p i = 1)
    (hm : ∀ u ∈ gamma G i, ∀ v ∈ gamma G i, (u*v)^p = u^p * v^p)
    (hz : ∀ z ∈ gamma G (i+1), z^p = 1) :
    Nat.card (pPowers p (gamma G i)) ≤ p := by
  let f : gamma G i →* G :=
    { toFun := fun u => u.val ^ p
      map_one' := one_pow p
      map_mul' := fun u v => hm _ u.property _ v.property }
  have hr : pPowers p (gamma G i) ≤ f.range :=
    (pPowers_le_iff p).mpr fun u hu => ⟨⟨u,hu⟩, rfl⟩
  have hk : (gamma G (i+1)).subgroupOf (gamma G i) ≤ f.ker :=
    fun u hu => hz _ hu
  apply (Subgroup.card_le_of_le hr).trans
  rw [← Subgroup.index_ker, ← singleton_index hp hg hi]
  exact Subgroup.index_antitone hk

/-- A lower central term starting more than one third of the way
through the series has central commutators. -/
theorem commute_comm {x y z : G} (hx : x ∈ gamma G i) (hy : y ∈ gamma G i)
    (hz : z ∈ gamma G i) (ht : gamma G (i+i+1+i+1) = ⊥) :
    Commute x ⁅y,z⁆ := by
  apply Commute.symm
  rw [← commutatorElement_eq_one_iff_commute]
  have hu := Power.gamma_comm G i i (Subgroup.commutator_mem_commutator hy hz)
  have hv := Power.gamma_comm G (i+i+1) i (Subgroup.commutator_mem_commutator hu hx)
  rwa [ht, Subgroup.mem_bot] at hv

/-- At class two the p-th power map is multiplicative as soon as the
commutators have exponent dividing p and p is odd. -/
theorem mul_pow_of_tail (hp : p.Prime) (ho : 2 < p)
    (hi : 1 ≤ i) (ht : gamma G (i+i+1+i+1) = ⊥)
    (hz : ∀ z ∈ gamma G (i+2), z^p = 1) :
    ∀ x ∈ gamma G i, ∀ y ∈ gamma G i, (x*y)^p = x^p * y^p := by
  intro x hx y hy
  have hxy := Power.gamma_comm G i i (Subgroup.commutator_mem_commutator hy hx)
  have he := hz _ (gamma_anti G (show i+2 ≤ i+i+1 by omega) hxy)
  obtain ⟨k,hk⟩ := hp.dvd_choose_self (k := 2) (by decide) ho
  rw [mul_pow_class_two (commute_comm hx hy hx ht) (commute_comm hy hy hx ht), hk,
    pow_mul, he, one_pow, one_mul]

variable [Finite G]

/-- The descent step. A noncentral power image would contain the
penultimate term. Its commutator with the whole group would then
force the next power image of order at most p to contain the wide end. -/
theorem exp_step (hp : p.Prime) (hg : IsPGroup p G) (ho : 2 < p)
    (hi : 1 ≤ i) (hib : i ≤ b) (hc : b+2 ≤ i+i+1+i+1)
    (ht : gamma G (b+2) = ⊥) (he : p < Nat.card (gamma G (b+1)))
    (hw : ∀ k, i ≤ k → k ≤ b → width G p k = 1)
    (hz : ∀ z ∈ gamma G (i+2), z^p = 1) :
    ∀ z ∈ gamma G (i+1), z^p = 1 := by
  have ht' : gamma G (i+i+1+i+1) = ⊥ :=
    le_bot_iff.mp ((gamma_anti G hc).trans_eq ht)
  have hm := mul_pow_of_tail hp ho hi ht' hz
  apply pow_trivial_of_central hm
  have hend : gamma G (b+1) ≤ Subgroup.center G :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp ht
  apply le_trans _ hend
  rcases hib.eq_or_lt with rfl | hlt
  · rw [pPowers_le_iff]
    intro x hx
    rw [← singleton_index hp hg (hw i le_rfl le_rfl)]
    exact (gamma G (i+1)).pow_relIndex_mem hx
  · apply normal_tail hp hg hw hib _ (pPowers_le p _)
    intro hsub
    have hcomm : ⁅pPowers p (gamma G i), (⊤ : Subgroup G)⁆ ≤
        pPowers p (gamma G (i+1)) := by
      apply comm_pPowers_le
      intro x hx y hy
      rw [← pow_comm hm hx]
      exact pow_mem_pPowers p (Subgroup.commutator_mem_commutator hx hy)
    have hle : gamma G (b+1) ≤ pPowers p (gamma G (i+1)) :=
      (Subgroup.commutator_mono_left hsub).trans hcomm
    apply he.not_ge
    apply (Subgroup.card_le_of_le hle).trans
    have hn := gamma_anti G (Nat.le_succ i)
    exact card_pow_le hp hg (hw (i+1) (by omega) hlt)
      (fun x hx y hy => hm x (hn hx) y (hn hy)) hz

/-- In a class-two tail of singleton factors ending at a wide central
term, the commutator with the ambient group has exponent dividing p. -/
theorem exp_tail (hp : p.Prime) (hg : IsPGroup p G) (ho : 2 < p)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : b+2 ≤ a+a+1+a+1)
    (ht : gamma G (b+2) = ⊥) (he : p < Nat.card (gamma G (b+1)))
    (hw : ∀ k, a ≤ k → k ≤ b → width G p k = 1) :
    ∀ z ∈ gamma G (a+1), z^p = 1 := by
  have aux (n : ℕ) : ∀ i, a ≤ i → i+n = b+1 → ∀ z ∈ gamma G (i+1), z^p = 1 := by
    induction n with
    | zero =>
      intro i _ hi z hz
      have hi' : i+1 = b+2 := by omega
      rw [hi', ht, Subgroup.mem_bot] at hz
      rw [hz, one_pow]
    | succ n ih =>
      intro i hi heq
      exact exp_step hp hg ho (by omega) (b := b) (by omega) (by omega) ht he
        (fun k hk => hw k (hi.trans hk)) (ih (i+1) (by omega) (by omega))
  exact aux (b+1-a) a le_rfl (by omega)

end Kourovka1489.LongPower

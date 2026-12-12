import K1845.Defs

noncomputable section
namespace K1845
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {p n : ℕ}

namespace MaxClass

/-- A normal subgroup covering a lower central factor contains the whole term. -/
theorem le_of_sup_next (h : MaxClass G p n) {i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (N : Subgroup G) [N.Normal] (hN : L G i ≤ N ⊔ L G (i+1)) : L G i ≤ N := by
  have aux : ∀ j, i + 1 ≤ j → L G i ≤ N ⊔ L G j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hN
    | succ j hj ih =>
      have step : L G (i + 1) ≤ N ⊔ L G (j + 1) := by
        rw [L_step hi, L_step (by omega : 1 ≤ j)]
        apply (commutator_mono_left ih).trans
        rw [commutator_sup_right]
        exact sup_le_sup (commutator_le_left _ _) le_rfl
      exact hN.trans (sup_le le_sup_left step)
  simpa only [h.last, sup_bot_eq] using aux n hin

/-- No two consecutive nonterminal terms coincide. -/
theorem strictStep (h : MaxClass G p n) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    L G (i+1) < L G i := by
  refine lt_of_le_not_ge (antiL (by omega)) ?_
  intro he
  have hz := h.le_of_sup_next hi hin ⊥ (he.trans le_sup_right)
  exact h.prior (eq_bot_iff.mpr ((antiL (by omega : i ≤ n - 1)).trans hz))

/-- The abelianization is noncyclic. A cyclic one would make the quotient
by the third term a cyclic extension of a central subgroup. -/
theorem notCyclic (h : MaxClass G p n) : ¬ IsCyclic (G ⧸ L G 2) := by
  intro hc
  have h32 : L G 3 ≤ (QuotientGroup.mk' (L G 2)).ker := by
    rw [QuotientGroup.ker_mk']
    exact antiL (by decide)
  let f := QuotientGroup.lift (L G 3) (QuotientGroup.mk' (L G 2)) h32
  have hker : f.ker ≤ center (G ⧸ L G 3) := by
    dsimp only [f]
    rw [QuotientGroup.ker_lift, QuotientGroup.ker_mk',
      ← commutator_top_right_eq_bot_iff_le_center]
    have hm := congrArg (Subgroup.map (QuotientGroup.mk' (L G 3)))
      (L_step (G := G) (i := 2) (by decide))
    rw [map_commutator, Subgroup.map_top, QuotientGroup.range_mk', QuotientGroup.map_mk'_self] at hm
    exact hm.symm
  have hcomm := f.isMulCommutative_of_isCyclic_of_ker_le_center hker
  have hle : L G 2 ≤ L G 3 :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm
  exact (h.strictStep (by decide : 1 ≤ 2) h.big).not_ge hle

variable [Finite G] [hp : Fact p.Prime]

omit [Finite G] in
private theorem cardPow (h : MaxClass G p n) (S : Subgroup G) :
    ∃ a : ℕ, Nat.card S = p ^ a := by
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp.out).mp
    (S.card_subgroup_dvd_card.trans h.card.dvd)
  exact ⟨a, ha⟩

/-- Each step across a nontrivial lower central factor costs at least
one power of the prime. -/
private theorem gap (h : MaxClass G p n) {i j a b : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n)
    (ha : Nat.card (L G i) = p ^ a) (hb : Nat.card (L G j) = p ^ b) :
    b + j ≤ a + i := by
  induction j, hij using Nat.le_induction generalizing b with
  | base =>
    have := Nat.pow_right_injective hp.out.two_le (ha.symm.trans hb)
    omega
  | succ j hij ih =>
    obtain ⟨d, hd⟩ := h.cardPow (L G j)
    have hlt := card_lt_of_lt (h.strictStep (hi.trans hij) (by omega : j < n))
    rw [hd, hb, Nat.pow_lt_pow_iff_right hp.out.one_lt] at hlt
    have := ih (by omega) hd
    omega

/-- Factor orders in a maximal-class group. -/
theorem layerCard (h : MaxClass G p n) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    Nat.card (L G i) = p^(n-i) := by
  obtain ⟨a, ha⟩ := h.cardPow (L G 2)
  obtain ⟨b, hb⟩ := h.cardPow (L G i)
  obtain ⟨c, hc⟩ := (IsPGroup.of_card h.card).index (L G 2)
  have hc2 : 2 ≤ c := by
    by_contra! hc2
    apply h.notCyclic
    apply isCyclic_of_card_dvd_prime (p := p)
    rw [← index_eq_card, hc]
    exact (pow_dvd_pow p (by omega : c ≤ 1)).trans (by simp)
  have hadd := (L G 2).card_mul_index
  rw [ha, hc, h.card, ← pow_add] at hadd
  have hsum := Nat.pow_right_injective hp.out.two_le hadd
  have hleft := h.gap (by decide : 1 ≤ 2) hi hin ha hb
  have hright := h.gap (by omega : 1 ≤ i) hin le_rfl hb
    (show Nat.card (L G n) = p ^ 0 by rw [h.last, card_bot, pow_zero])
  rw [hb, show b = n-i by omega]

theorem quotientCard (h : MaxClass G p n) :
    Nat.card (G ⧸ L G 2) = p^2 := by
  have h2 := h.layerCard (i := 2) le_rfl (by have := h.big; omega)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := L G 2))
  rw [← card_eq_card_quotient_mul_card_subgroup, h.card, h2, ← pow_add,
    Nat.add_sub_of_le (by have := h.big; omega : 2 ≤ n)]

theorem pow_mem (h : MaxClass G p n) (x : G) : x^p ∈ L G 2 := by
  let y := QuotientGroup.mk' (L G 2) x
  have hd := orderOf_dvd_natCard y
  rw [h.quotientCard] at hd
  obtain ⟨a, ha, he⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  have ha1 : a ≤ 1 := by
    by_contra! h'
    apply h.notCyclic
    apply isCyclic_of_orderOf_eq_card y
    rw [he, h.quotientCard, show a = 2 by omega]
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' (L G 2) (x ^ p) = 1
  rw [map_pow]
  apply orderOf_dvd_iff_pow_eq_one.mp
  change orderOf y ∣ p
  rw [he]
  exact (pow_dvd_pow p ha1).trans (by simp)

theorem layerQuotientCard (h : MaxClass G p n) {i : ℕ} (hi : 2 ≤ i) (hin : i < n) :
    Nat.card (L G i ⧸ (L G (i+1)).subgroupOf (L G i)) = p := by
  let S := (L G (i+1)).subgroupOf (L G i)
  have hS : Nat.card S = Nat.card (L G (i+1)) :=
    Nat.card_congr (subgroupOfEquivOfLe (antiL (by omega : i ≤ i+1))).toEquiv
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
  rw [← card_eq_card_quotient_mul_card_subgroup, hS, h.layerCard hi hin.le,
    h.layerCard (i := i+1) (by omega) hin]
  rw [← pow_succ', show n-(i+1)+1 = n-i by omega]

/-- A coordinate on a prime-order factor, extended by zero off the domain. -/
theorem coord (h : MaxClass G p n) {i : ℕ} (hi : 2 ≤ i) (hin : i < n) :
    Nonempty (Coord G p i) := by
  classical
  let S := (L G (i+1)).subgroupOf (L G i)
  let e : (L G i ⧸ S) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (h.layerQuotientCard hi hin) (Nat.card_zmod p)
  let φ := e.toMonoidHom.comp (QuotientGroup.mk' S)
  let v : G → ZMod p := fun x => if hx : x ∈ L G i then (φ ⟨x, hx⟩).toAdd else 0
  have hv (x : G) (hx : x ∈ L G i) : v x = (φ ⟨x, hx⟩).toAdd := dite_eq_left hx
  refine ⟨⟨v, ?_, ?_, ?_⟩⟩
  · intro x y hx hy
    rw [hv _ ((L G i).mul_mem hx hy), hv _ hx, hv _ hy]
    rw [← toAdd_mul, ← map_mul]
    rfl
  · intro x hx
    rw [hv _ hx, toAdd_eq_zero]
    change e (QuotientGroup.mk' S ⟨x,hx⟩) = 1 ↔ _
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff (⟨x,hx⟩ : L G i)
  · intro z
    obtain ⟨y, hy⟩ := e.surjective (Multiplicative.ofAdd z)
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective S y
    refine ⟨x, x.property, (hv _ x.property).trans ?_⟩
    exact congrArg Multiplicative.toAdd ((congrArg e hx).trans hy)

/-- Every normal subgroup lying inside the commutator subgroup is a term. -/
theorem term (h : MaxClass G p n) (N : Subgroup G) [N.Normal] (hN : N ≤ L G 2) :
    ∃ i, 2 ≤ i ∧ i ≤ n ∧ N = L G i := by
  suffices ∀ i, i ≤ n → 2 ≤ i → N ≤ L G i →
      ∃ j, 2 ≤ j ∧ j ≤ n ∧ N = L G j from
    this 2 (by have := h.big; omega) le_rfl hN
  intro i hin
  induction hin using Nat.decreasingInduction with
  | self =>
    intro hi hle
    exact ⟨n, hi, le_rfl, le_antisymm hle (h.last ▸ bot_le)⟩
  | of_succ i hin ih =>
    intro hi hle
    by_cases hn : N ≤ L G (i+1)
    · exact ih (by omega) hn
    refine ⟨i, hi, by omega, le_antisymm hle
      (h.le_of_sup_next (by omega) (by omega) N ?_)⟩
    let U := N ⊔ L G (i+1)
    have hlo : L G (i+1) < U :=
      lt_of_le_not_ge le_sup_right (fun hU => hn (le_sup_left.trans hU))
    have hup : U ≤ L G i := sup_le hle (antiL (by omega))
    by_contra hnot
    have hlt := card_lt_of_lt (lt_of_le_not_ge hup hnot)
    have hgt := card_lt_of_lt hlo
    obtain ⟨a, ha⟩ := h.cardPow U
    rw [ha, h.layerCard hi (by omega), Nat.pow_lt_pow_iff_right hp.out.one_lt] at hlt
    rw [ha, h.layerCard (i := i+1) (by omega) (by omega),
      Nat.pow_lt_pow_iff_right hp.out.one_lt] at hgt
    omega

end MaxClass
end K1845

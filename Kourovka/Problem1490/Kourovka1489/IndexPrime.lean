import Mathlib

/-!
# Conjugacy classes across a normal subgroup of prime index

Count commuting pairs in the subgroup, with one entry from the subgroup, and
in the entire group. The correction term counts the classes of the subgroup
fixed by every ambient conjugation.
-/

namespace Kourovka1489

variable {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {p : ℕ}

/-- An `H`-class is stable if it is fixed by every conjugation from `G`. -/
def indexPrimeStable (q : ConjClasses H) : Prop :=
  ∀ g : G, ConjClasses.map (MulAut.conjNormal g : MulAut H).toMonoidHom q = q

theorem indexPrimeStable_one : indexPrimeStable H (ConjClasses.mk 1) := by
  intro g
  change ConjClasses.mk ((MulAut.conjNormal g : MulAut H) 1) = _
  rw [map_one]

theorem indexPrimeStable_pow (x : H) (hx : indexPrimeStable H (ConjClasses.mk x)) (n : ℕ) :
    indexPrimeStable H (ConjClasses.mk (x ^ n)) := by
  intro g
  have h : IsConj (MulAut.conjNormal g x) x := ConjClasses.mk_eq_mk_iff_isConj.mp (hx g)
  change ConjClasses.mk (MulAut.conjNormal g (x ^ n)) = _
  rw [map_pow]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (h.pow n)

/-- A class is stable exactly when its ambient centralizer maps onto `G/H`. -/
theorem indexPrimeStable_iff_map_eq_top (x : H) :
    indexPrimeStable H (ConjClasses.mk x) ↔
      (Subgroup.centralizer {x.val}).map (QuotientGroup.mk' H) = ⊤ := by
  constructor
  · intro hx
    apply top_unique
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H y
    have h : IsConj x (MulAut.conjNormal g x) :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (hx g)).symm
    obtain ⟨a, ha⟩ := isConj_iff.mp h
    have ha' : a.val * x.val * a.val⁻¹ = g * x.val * g⁻¹ := congrArg Subtype.val ha
    refine ⟨a.val⁻¹ * g, Subgroup.mem_centralizer_singleton_iff.mpr ?_, ?_⟩
    · apply mul_inv_eq_iff_eq_mul.mp
      calc
        _ = a.val⁻¹ * (g * x.val * g⁻¹) * a.val := by group
        _ = x.val := by rw [← ha']; group
    · have he : QuotientGroup.mk' H a.val = 1 :=
        (QuotientGroup.eq_one_iff a.val).mpr a.property
      rw [map_mul, map_inv, he, inv_one, one_mul]
  · intro ht g
    have hg : QuotientGroup.mk' H g ∈
        (Subgroup.centralizer {x.val}).map (QuotientGroup.mk' H) := by rw [ht]; trivial
    obtain ⟨k, hk, he⟩ := hg
    have hk' : k * x.val * k⁻¹ = x.val := by
      rw [Subgroup.mem_centralizer_singleton_iff.mp hk, mul_inv_cancel_right]
    have hh : g / k ∈ H := QuotientGroup.eq_iff_div_mem.mp he.symm
    let a : H := ⟨g / k, hh⟩
    have ha : a.val * k = g := div_mul_cancel g k
    change ConjClasses.mk (MulAut.conjNormal g x) = ConjClasses.mk x
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    apply IsConj.symm
    refine isConj_iff.mpr ⟨a, Subtype.ext ?_⟩
    change a.val * x.val * a.val⁻¹ = g * x.val * g⁻¹
    calc
      _ = a.val * (k * x.val * k⁻¹) * a.val⁻¹ := by rw [hk']
      _ = (a.val * k) * x.val * (a.val * k)⁻¹ := by group
      _ = _ := by rw [ha]

namespace IndexPrime

private noncomputable def ambient (x : G) : ℕ := Nat.card (Subgroup.centralizer {x})

private noncomputable def inside (x : G) : ℕ :=
  Nat.card ((Subgroup.centralizer {x}).subgroupOf H)

omit [H.Normal] in
private theorem inside_on_subgroup (x : H) : inside H x.val = ambient x := by
  have he : (Subgroup.centralizer {x.val}).subgroupOf H = Subgroup.centralizer {x} := by
    ext y
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  unfold inside ambient
  rw [he]

private theorem centralizer_factor (x : G) :
    Nat.card ((Subgroup.centralizer {x}).map (QuotientGroup.mk' H)) * inside H x =
      ambient x := by
  have h : inside H x = Nat.card (H ⊓ Subgroup.centralizer {x} : Subgroup G) := by
    unfold inside
    rw [← Subgroup.card_map_of_injective H.subtype_injective,
      Subgroup.subgroupOf_map_subtype, inf_comm]
  rw [h, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  exact Subgroup.relIndex_mul_card _ _

private theorem map_dichotomy (hp : p.Prime) (hi : H.index = p) (x : G) :
    (Subgroup.centralizer {x}).map (QuotientGroup.mk' H) = ⊥ ∨
    (Subgroup.centralizer {x}).map (QuotientGroup.mk' H) = ⊤ := by
  have h : Nat.card (G ⧸ H) = p := hi
  have : Fact (Nat.card (G ⧸ H)).Prime := ⟨h.symm ▸ hp⟩
  exact Subgroup.eq_bot_or_eq_top_of_prime_card _

private theorem outside_factor (hp : p.Prime) (hi : H.index = p) {x : G} (hx : x ∉ H) :
    ambient x = p * inside H x := by
  have ht : (Subgroup.centralizer {x}).map (QuotientGroup.mk' H) = ⊤ := by
    rcases map_dichotomy H hp hi x with hb | ht
    · have hm : QuotientGroup.mk' H x ∈
          (Subgroup.centralizer {x}).map (QuotientGroup.mk' H) :=
        ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl, rfl⟩
      rw [hb, Subgroup.mem_bot] at hm
      exact (hx ((QuotientGroup.eq_one_iff x).mp hm)).elim
    · exact ht
  have h := (centralizer_factor H x).symm
  have he : Nat.card (G ⧸ H) = p := hi
  rwa [ht, Subgroup.card_top, he] at h

private theorem subgroup_factor (hp : p.Prime) (hi : H.index = p) (x : H)
    [Decidable (indexPrimeStable H (ConjClasses.mk x))] :
    ambient x.val =
      (1 + if indexPrimeStable H (ConjClasses.mk x) then p-1 else 0) * ambient x := by
  have h := (centralizer_factor H x.val).symm
  rw [inside_on_subgroup] at h
  by_cases hs : indexPrimeStable H (ConjClasses.mk x)
  · have ht := (indexPrimeStable_iff_map_eq_top H x).mp hs
    have he : Nat.card (G ⧸ H) = p := hi
    rw [ht, Subgroup.card_top, he] at h
    rw [ite_eq_left hs, show 1 + (p-1) = p by have := hp.two_le; omega]
    exact h
  · have hb := (map_dichotomy H hp hi x.val).resolve_right
      (mt (indexPrimeStable_iff_map_eq_top H x).mpr hs)
    rw [hb, Subgroup.card_bot] at h
    rw [ite_eq_right hs, add_zero]
    exact h

private theorem class_mul_centralizer (x : G) :
    Nat.card {y : G // ConjClasses.mk y = ConjClasses.mk x} * ambient x = Nat.card G := by
  have he : {y : G | ConjClasses.mk y = ConjClasses.mk x} = conjugatesOf x := by
    ext y
    exact ConjClasses.mk_eq_mk_iff_isConj.trans isConj_comm
  have h := (Subgroup.centralizer {x}).index_mul_card
  rw [Subgroup.index_centralizer_eq_ncard, ← he, ← Nat.card_coe_set_eq] at h
  exact h

/-- Each whole conjugacy class contributes its weight times the order of the group. -/
private theorem weighted_sum [Fintype G] [Fintype (ConjClasses G)] (w : ConjClasses G → ℕ) :
    (∑ x : G, w (ConjClasses.mk x) * ambient x) =
      (∑ q : ConjClasses G, w q) * Nat.card G := by
  classical
  rw [← Fintype.sum_fiberwise ConjClasses.mk, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro q _
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep q
  let F := {y : G // ConjClasses.mk y = ConjClasses.mk x}
  have hpos : 0 < Nat.card F :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x, rfl⟩⟩, inferInstance⟩
  have he (y : F) : ambient y.val = ambient x := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    have h := class_mul_centralizer y.val
    rw [y.property] at h
    exact h.trans (class_mul_centralizer x).symm
  calc
    _ = ∑ _y : F, w (ConjClasses.mk x) * ambient x := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [y.property, he y]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        mul_left_comm, class_mul_centralizer]

private theorem ambient_sum (A : Type*) [Group A] [Fintype A] :
    (∑ x : A, ambient x) = Nat.card (ConjClasses A) * Nat.card A := by
  classical
  simpa only [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] using weighted_sum (fun _ : ConjClasses A => 1)

omit [H.Normal] in
private theorem subgroup_sum [Fintype G] [DecidablePred (· ∈ H)] :
    Nat.card H = ∑ g : G, if g ∈ H then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [H.Normal] in
/-- Swap the two entries of a mixed commuting pair. -/
private theorem mixed_sum [Fintype G] [Fintype H] :
    (∑ x : G, inside H x) = ∑ y : H, ambient y.val := by
  classical
  unfold inside ambient
  calc
    _ = ∑ x : G, ∑ y : H, if y.val * x = x * y.val then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [subgroup_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [subgroup_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Subgroup.mem_centralizer_singleton_iff, eq_comm (a := x * y.val)]

/-- The mixed count gives each stable class of the subgroup multiplicity `p`
and each other class multiplicity one. -/
private theorem count_mixed_classes [Fintype H] (hp : p.Prime) (hi : H.index = p) :
    (∑ y : H, ambient y.val) =
      (Nat.card (ConjClasses H) + (p-1) * Nat.card {q // indexPrimeStable H q}) *
        Nat.card H := by
  classical
  let w : ConjClasses H → ℕ := fun q => 1 + if indexPrimeStable H q then p-1 else 0
  have hw : (∑ q : ConjClasses H, w q) =
      Nat.card (ConjClasses H) + (p-1) * Nat.card {q // indexPrimeStable H q} := by
    unfold w
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, smul_eq_mul, mul_one, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm _ (p-1)]
  rw [← hw, ← weighted_sum]
  exact Finset.sum_congr rfl (fun x _ => subgroup_factor H hp hi x)

/-- For an outside entry the ambient centralizer is `p` times as large as its
intersection with the subgroup. Split both sums at the subgroup. -/
private theorem count_all [Fintype G] [DecidablePred (· ∈ H)]
    (hp : p.Prime) (hi : H.index = p) :
    (∑ x : G, ambient x) + p * (∑ x : H, ambient x) =
      (∑ x : H, ambient x.val) + p * (∑ x : G, inside H x) := by
  classical
  have hsub : (∑ x : H, inside H x.val) = ∑ x : H, ambient x :=
    Finset.sum_congr rfl fun x _ => inside_on_subgroup H x
  have hout : (∑ x : {g : G // g ∉ H}, ambient x.val) =
      p * (∑ x : {g : G // g ∉ H}, inside H x.val) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => outside_factor H hp hi x.property
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H) ambient,
    ← Fintype.sum_subtype_add_sum_subtype (· ∈ H) (inside H), hout, hsub]
  ring

end IndexPrime

open IndexPrime in
/-- The class number formula for an arbitrary finite group and a normal
subgroup of prime index. -/
theorem indexPrime_class_count [Finite G] (hp : p.Prime) (hi : H.index = p) :
    p * Nat.card (ConjClasses G) = Nat.card (ConjClasses H) +
      (p^2 - 1) * Nat.card {q // indexPrimeStable H q} := by
  classical
  let := Fintype.ofFinite G
  have h := count_all H hp hi
  have hg : Nat.card G = p * Nat.card H := by rw [← hi, Subgroup.index_mul_card]
  rw [mixed_sum H, ambient_sum G, ambient_sum H, count_mixed_classes H hp hi, hg] at h
  have hs : p^2 - 1 = (p+1)*(p-1) := by
    have ha : p-1+1 = p := Nat.sub_add_cancel hp.one_lt.le
    have ht : p^2 = (p+1)*(p-1)+1 := by
      nlinarith [congrArg (fun t : ℕ => (p+1)*t) ha]
    omega
  rw [hs]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  let t := p * (Nat.card (ConjClasses H) * Nat.card H)
  have he : p * Nat.card (ConjClasses G) * Nat.card H + t =
      (Nat.card (ConjClasses H) + (p+1)*(p-1) * Nat.card {q // indexPrimeStable H q}) *
        Nat.card H + t := by
    calc
      _ = Nat.card (ConjClasses G) * (p * Nat.card H) +
          p * (Nat.card (ConjClasses H) * Nat.card H) := by unfold t; ring
      _ = _ := h
      _ = _ := by unfold t; ring
  exact Nat.add_right_cancel he

end Kourovka1489

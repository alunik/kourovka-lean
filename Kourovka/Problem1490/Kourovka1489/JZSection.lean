import Kourovka1489.JZCentralizer

/-!
The elementary abelian section in Jaikin-Zapirain's rank argument. All normal
subgroups are chosen in the ambient finite p-group. We use the Frattini
subgroup of the indicated lower central term.
-/

namespace Kourovka1489.JZSection

open Subgroup

universe u

variable {G : Type u} [Group G] [Finite G] {p d s : ℕ}

/-- The p-th powers lie in the intersection of the maximal subgroups. -/
theorem pow_mem_frattini (hp : p.Prime) (hg : IsPGroup p G) (x : G) :
    x ^ p ∈ frattini G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  intro M hm
  let : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  rw [← hg.isCoatom_iff_index_eq_prime.mp hm]
  exact M.pow_index_mem x

/-- The Frattini quotient is abelian because every maximal subgroup has
prime index and is normal. -/
theorem commutator_le_frattini (hp : p.Prime) (hg : IsPGroup p G) :
    _root_.commutator G ≤ frattini G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hm
  let : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  have hcard : Nat.card (G ⧸ M) = p :=
    M.index_eq_card.symm.trans (hg.isCoatom_iff_index_eq_prime.mp hm)
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
    (isCyclic_of_prime_card hcard).isMulCommutative

/-- A nontrivial normal subgroup contains a central subgroup of order p. -/
theorem exists_central_le (hp : p.Prime) (hg : IsPGroup p G)
    (D : Subgroup G) [D.Normal] (hd : D ≠ ⊥) :
    ∃ C : Subgroup G, C.Normal ∧ C ≤ D ∧ Nat.card C = p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  have hn := Group.IsNilpotent.inf_center_ne_bot_of_normal hd
  have hne := mt (Subgroup.eq_bot_iff_card _).mpr hn
  have hdiv := (hg.to_subgroup (D ⊓ center G)).card_eq_or_dvd.resolve_left hne
  obtain ⟨C, hc, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le hp
    (D ⊓ center G) (n := 1) (by rw [pow_one]; exact hdiv)
  rw [pow_one] at hc
  exact ⟨C, normal_of_le_center (hle.trans inf_le_right), hle.trans inf_le_left, hc⟩

omit [Finite G] in
theorem relIndex_eq_card_map (R D : Subgroup G) [R.Normal] :
    R.relIndex D = Nat.card (D.map (QuotientGroup.mk' R)) := by
  have h := Subgroup.relIndex_ker D (QuotientGroup.mk' R)
  rwa [QuotientGroup.ker_mk'] at h

/-- Enlarge R by a single central layer in the quotient, staying inside D. -/
theorem enlarge (hp : p.Prime) (hg : IsPGroup p G)
    (D : Subgroup G) [D.Normal] (R : Subgroup G) [R.Normal]
    (hr : R ≤ D) (hi : 1 < R.relIndex D) :
    ∃ T : Subgroup G, T.Normal ∧ R ≤ T ∧ T ≤ D ∧ R.relIndex T = p := by
  let q := QuotientGroup.mk' R
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective R
  have hk : q.ker = R := QuotientGroup.ker_mk' R
  let : (D.map q).Normal := Subgroup.Normal.map inferInstance q hq
  rw [relIndex_eq_card_map] at hi
  have hd : D.map q ≠ ⊥ := (Subgroup.one_lt_card_iff_ne_bot _).mp hi
  obtain ⟨C, hn, hc, hcard⟩ := exists_central_le hp (hg.to_quotient R) (D.map q) hd
  refine ⟨C.comap q, hn.comap q, ?_, ?_, ?_⟩
  · exact hk.ge.trans (C.ker_le_comap q)
  · exact (Subgroup.comap_mono hc).trans
      (Subgroup.comap_map_eq_self (f := q) (hk.le.trans hr)).le
  · have he : (C.comap q).map q = C := Subgroup.map_comap_eq_self_of_surjective hq C
    exact (relIndex_eq_card_map _ _).trans ((congrArg (fun B : Subgroup (G ⧸ R) =>
      Nat.card B) he).trans hcard)

/-- Refine any interval of normal subgroups to attain a prescribed power of p
as relative index. -/
theorem exists_intermediate (hp : p.Prime) (hg : IsPGroup p G)
    (D : Subgroup G) [D.Normal] (R : Subgroup G) [R.Normal]
    (hr : R ≤ D) (hi : p ^ d ≤ R.relIndex D) :
    ∃ N : Subgroup G, N.Normal ∧ R ≤ N ∧ N ≤ D ∧ N.relIndex D = p ^ d := by
  let : Fact p.Prime := ⟨hp⟩
  have aux (e : ℕ) (B : Subgroup G) [B.Normal] (hb : B ≤ D) (he : B.relIndex D = p ^ (d + e)) :
      ∃ N : Subgroup G, N.Normal ∧ B ≤ N ∧ N ≤ D ∧ N.relIndex D = p ^ d := by
    induction e generalizing B with
    | zero => exact ⟨B, inferInstance, le_rfl, hb, he⟩
    | succ e ih =>
      have hlt : 1 < B.relIndex D := by
        rw [he]
        exact one_lt_pow₀ hp.one_lt (by omega)
      obtain ⟨T, hn, hbt, htd, hbi⟩ := enlarge hp hg D B hb hlt
      have ht : T.relIndex D = p ^ (d + e) := by
        have htower := Subgroup.relIndex_mul_relIndex B T D hbt htd
        rw [hbi, he, ← Nat.add_assoc, pow_succ'] at htower
        exact Nat.eq_of_mul_eq_mul_left hp.pos htower
      obtain ⟨N, hn', htn, hnd, hni⟩ := ih T htd ht
      exact ⟨N, hn', hbt.trans htn, hnd, hni⟩
  obtain ⟨m, hm⟩ := (hg.to_subgroup D).exists_card_eq
  have hdv := R.relIndex_dvd_card D
  rw [hm] at hdv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdv
  rw [hk, Nat.pow_le_pow_iff_right hp.one_lt] at hi
  exact aux (k - d) R hr (by rw [Nat.add_sub_of_le hi, hk])

omit [Finite G] in
theorem frattini_relIndex (D : Subgroup G) :
    ((frattini D).map D.subtype).relIndex D = Nat.card (D ⧸ frattini D) := by
  change (((frattini D).map D.subtype).comap D.subtype).index = _
  rw [Subgroup.comap_map_eq_self_of_injective D.subtype_injective, Subgroup.index_eq_card]

/-- The exact normal section together with the kernel and image properties. -/
structure RankSection (p s : ℕ) (D N : Subgroup G) [N.Normal] : Prop where
  frattini_le : (frattini D).map D.subtype ≤ N
  le : N ≤ D
  index : N.relIndex D = p ^ (p ^ s + 1)
  commutator_le : ⁅D, D⁆ ≤ N
  powers : ∀ x ∈ D, x ^ p ∈ N
  normal : (D.map (QuotientGroup.mk' N)).Normal
  card : Nat.card (D.map (QuotientGroup.mk' N)) = p ^ (p ^ s + 1)
  abelian : IsMulCommutative (D.map (QuotientGroup.mk' N))
  exponent : ∀ z : D.map (QuotientGroup.mk' N), z ^ p = 1

/-- Construct the normal elementary abelian quotient of D of exactly the
specified order inside a quotient of the ambient group. -/
theorem exists_rank_section (hp : p.Prime) (hg : IsPGroup p G)
    (D : Subgroup G) [D.Normal]
    (hr : p ^ (p ^ s + 1) ≤ Nat.card (D ⧸ frattini D)) :
    ∃ N : Subgroup G, ∃ _ : N.Normal, RankSection p s D N := by
  rw [← frattini_relIndex] at hr
  obtain ⟨N, hn, hfn, hnd, hi⟩ :=
    exists_intermediate hp hg D _ (Subgroup.map_subtype_le _) hr
  have hcomm : ⁅D, D⁆ ≤ N := by
    rw [← D.map_subtype_commutator]
    exact (Subgroup.map_mono (commutator_le_frattini hp (hg.to_subgroup D))).trans hfn
  have hpow (x : G) (hx : x ∈ D) : x ^ p ∈ N :=
    hfn ⟨(⟨x, hx⟩ : D) ^ p, pow_mem_frattini hp (hg.to_subgroup D) _, rfl⟩
  refine ⟨N, hn, hfn, hnd, hi, hcomm, hpow,
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N),
    (relIndex_eq_card_map N D).symm.trans hi, ?_, ?_⟩
  · apply Subgroup.commutator_self_eq_bot_iff.mp
    rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hcomm
  · rintro ⟨_, x, hx, rfl⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change (QuotientGroup.mk' N x) ^ p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hpow x hx)

theorem RankSection.centralizers (hp : p.Prime) (hg : IsPGroup p G)
    {D N : Subgroup G} [N.Normal] (h : RankSection p s D N) (x : G ⧸ N) :
    p ^ (s + 2) ≤ Nat.card (Subgroup.centralizer ({x} : Set (G ⧸ N))) := by
  let := h.normal
  let := h.abelian
  exact JZCentralizer.centralizer_lower_bound hp (hg.to_quotient N) _
    h.exponent h.card.ge x

/-- The order of a lower central term bounds the remaining number of strict steps. -/
theorem class_le_of_gamma_card_le (hp : p.Prime) (hg : IsPGroup p G)
    (i b : ℕ) (hi : Nat.card (gamma G i) ≤ p ^ b) :
    Group.nilpotencyClass G ≤ i + b := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  have aux (n : ℕ) (hn : i + n ≤ Group.nilpotencyClass G) :
      Nat.card (gamma G (i + n)) * p ^ n ≤ Nat.card (gamma G i) := by
    induction n with
    | zero => rw [Nat.add_zero, pow_zero, mul_one]
    | succ n ih =>
      calc
        _ = Nat.card (gamma G (i + n + 1)) * p * p ^ n := by
          rw [pow_succ', mul_assoc, Nat.add_assoc i n 1]
        _ ≤ Nat.card (gamma G (i + n)) * p ^ n := Nat.mul_le_mul_right _
          (Power.subgroup_step hp hg (gamma_lt G (i := i + n) (by omega)))
        _ ≤ _ := ih (by omega)
  by_contra! bad
  have hb : p ^ (b + 1) ≤ p ^ b := calc
    _ ≤ Nat.card (gamma G (i + (b + 1))) * p ^ (b + 1) :=
      Nat.le_mul_of_pos_left _ Nat.card_pos
    _ ≤ _ := (aux _ (by omega)).trans hi
  rw [Nat.pow_le_pow_iff_right hp.one_lt] at hb
  omega

omit [Finite G] in
theorem quotient_gamma (N : Subgroup G) [N.Normal] (i : ℕ) :
    (gamma G i).map (QuotientGroup.mk' N) = gamma (G ⧸ N) i := by
  rw [gamma, Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]


/-- This works for any E lying within r factors of order p of the lower
central term D. In particular take E = D with r = 0, or E = Φ(D) with
r = 2^s in the second reduction at the prime two. -/
theorem RankSection.class_bounds (hp : p.Prime) (hg : IsPGroup p G)
    {E N : Subgroup G} [N.Normal] (h : RankSection p s E N) (r : ℕ)
    (hle : E ≤ gamma G (p ^ s - 1)) (hi : E.relIndex (gamma G (p ^ s - 1)) ≤ p ^ r) :
    0 < Group.nilpotencyClass (G ⧸ N) ∧
      Group.nilpotencyClass (G ⧸ N) ≤ 2 * p ^ s + r := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent (G ⧸ N) := (hg.to_quotient N).isNilpotent
  have hpos : 0 < p ^ s := pow_pos hp.pos _
  constructor
  · by_contra! hzero
    have hz : (⊤ : Subgroup (G ⧸ N)) = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hzero
    have hk : E.map (QuotientGroup.mk' N) = ⊥ := le_bot_iff.mp (le_top.trans hz.le)
    have hc := h.card
    rw [hk, Subgroup.card_bot] at hc
    exact (one_lt_pow₀ hp.one_lt (show p ^ s + 1 ≠ 0 by omega)).ne hc
  · have hb : Nat.card (gamma (G ⧸ N) (p ^ s - 1)) ≤ p ^ (p ^ s + 1 + r) := by
      rw [← quotient_gamma, ← relIndex_eq_card_map,
        ← Subgroup.relIndex_mul_relIndex N E _ h.le hle, h.index, pow_add _ _ r]
      exact Nat.mul_le_mul_left _ hi
    exact (class_le_of_gamma_card_le hp (hg.to_quotient N) _ _ hb).trans (by omega)


/-- The quotient needed for the class-number contradiction. -/
theorem exists_rank_quotient (hp : p.Prime) (hg : IsPGroup p G)
    (E : Subgroup G) [E.Normal] (r : ℕ)
    (hle : E ≤ gamma G (p ^ s - 1)) (hi : E.relIndex (gamma G (p ^ s - 1)) ≤ p ^ r)
    (hr : p ^ (p ^ s + 1) ≤ Nat.card (E ⧸ frattini E)) :
    ∃ N : Subgroup G, ∃ _ : N.Normal,
      0 < Group.nilpotencyClass (G ⧸ N) ∧
      Group.nilpotencyClass (G ⧸ N) ≤ 2 * p ^ s + r ∧
      ∀ x : G ⧸ N, p ^ (s + 2) ≤ Nat.card (Subgroup.centralizer ({x} : Set (G ⧸ N))) := by
  obtain ⟨N, hn, h⟩ := exists_rank_section hp hg E hr
  obtain ⟨hpos, hb⟩ := h.class_bounds hp hg r hle hi
  exact ⟨N, hn, hpos, hb, h.centralizers hp hg⟩


end Kourovka1489.JZSection

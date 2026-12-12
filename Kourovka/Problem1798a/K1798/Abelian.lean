import Mathlib

/-!
# The abelian group lemma for Kourovka 17.98(a)

The two diagonal arguments use the same observation. A subgroup can be
prescribed one region at a time, keeping every earlier decision fixed.
If each step can disagree with an arbitrary candidate, the subgroup
lattice cannot be countable.
-/

namespace K1798

universe u v

/-- The sets of decided points are the subgroups D. A step extends the previous
choice P without changing it on D and disagrees with the next candidate H. -/
private theorem diagonal {G : Type u} [Group G] (hc : Countable (Subgroup G))
    {σ : Type v} (D P : σ → Subgroup G) (start : σ)
    (step : ∀ s : σ, ∀ H : Subgroup G, ∃ t : σ,
      D s ≤ D t ∧ P s ≤ P t ∧ P t ⊓ D s ≤ P s ∧
        ∃ x ∈ D t, (x ∈ P t ↔ x ∉ H)) : False := by
  classical
  obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp hc
  choose nextS hnext using step
  let f : ℕ → σ := Nat.rec (motive := fun _ => σ) start (fun i s => nextS s (e i))
  let U : ℕ → Subgroup G := fun i => D (f i)
  let V : ℕ → Subgroup G := fun i => P (f i)
  have hs (i : ℕ) : U i ≤ U (i+1) ∧ V i ≤ V (i+1) ∧ V (i+1) ⊓ U i ≤ V i ∧
      ∃ x ∈ U (i+1), (x ∈ V (i+1) ↔ x ∉ e i) :=
    hnext (f i) (e i)
  have hU : Monotone U := monotone_nat_of_le_succ fun i => (hs i).1
  have hV : Monotone V := monotone_nat_of_le_succ fun i => (hs i).2.1
  have stable (i j : ℕ) (hij : i ≤ j) : V j ⊓ U i ≤ V i := by
    induction j, hij using Nat.le_induction with
    | base => exact inf_le_left
    | succ j hij ih =>
      intro x hx
      exact ih ⟨(hs j).2.2.1 ⟨hx.1, hU hij hx.2⟩, hx.2⟩
  obtain ⟨i, hi⟩ := he (iSup V)
  obtain ⟨x, hx, hne⟩ := (hs i).2.2.2
  rw [hi] at hne
  have hnot : x ∉ iSup V := by
    intro h
    obtain ⟨j, hj⟩ := (Subgroup.mem_iSup_of_directed hV.directed_le).mp h
    refine hne.mp ?_ h
    rcases le_total j (i+1) with hj' | hj'
    · exact hV hj' hj
    · exact stable _ _ hj' ⟨hj, hx⟩
  exact hnot (le_iSup V (i+1) (hne.mpr hnot))

private theorem countable_subgroups {G : Type u} [Group G]
    (h : Countable (Subgroup (G × G))) : Countable (Subgroup G) := by
  have hs : Function.Surjective (MonoidHom.fst G G) := fun x => ⟨(x, 1), rfl⟩
  exact (Subgroup.comap_injective hs).countable

private theorem countable_subgroup_of_subgroup {G : Type u} [Group G]
    (h : Countable (Subgroup G)) (K : Subgroup G) : Countable (Subgroup K) := by
  exact (Subgroup.map_injective K.subtype_injective).countable

private theorem countable_quotient_square {G : Type u} [CommGroup G]
    (h : Countable (Subgroup (G × G))) (B : Subgroup G) :
    Countable (Subgroup ((G ⧸ B) × (G ⧸ B))) := by
  let q := QuotientGroup.mk' B
  have hs : Function.Surjective (q.prodMap q) := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective B x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective B y
    exact ⟨(a, b), rfl⟩
  exact (Subgroup.comap_injective hs).countable

/-- Some finitely generated subgroup meets every nontrivial cyclic subgroup. -/
private theorem exists_essential_fg {A : Type u} [CommGroup A]
    (hc : Countable (Subgroup A)) :
    ∃ B : Subgroup A, B.FG ∧ ∀ x : A, Disjoint (Subgroup.zpowers x) B → x = 1 := by
  classical
  by_contra h
  let σ := {s : Subgroup A × Subgroup A // s.1 ≤ s.2 ∧ s.2.FG}
  refine diagonal hc (σ := σ) (fun s => s.val.2) (fun s => s.val.1)
    ⟨(⊥, ⊥), le_rfl, Subgroup.FG.bot⟩ ?_
  rintro ⟨⟨P, D⟩, hPD, hD⟩ H
  change P ≤ D at hPD
  change D.FG at hD
  have hn : ¬ ∀ x : A, Disjoint (Subgroup.zpowers x) D → x = 1 :=
    fun hw => h ⟨D, hD, hw⟩
  push Not at hn
  obtain ⟨x, hx, hx1⟩ := hn
  have hxD : x ∉ D :=
    fun hxd => hx1 (Subgroup.disjoint_def.mp hx (Subgroup.mem_zpowers x) hxd)
  have hfg : (Subgroup.zpowers x).FG :=
    (Subgroup.fg_iff _).mpr ⟨{x}, (Subgroup.zpowers_eq_closure x).symm, Set.finite_singleton x⟩
  have hx' : x ∈ D ⊔ Subgroup.zpowers x :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  by_cases hH : x ∈ H
  · refine ⟨⟨(P, D ⊔ Subgroup.zpowers x), hPD.trans le_sup_left, hD.sup hfg⟩,
      le_sup_left, le_rfl, inf_le_left, x, hx', ?_⟩
    exact ⟨fun hp => (hxD (hPD hp)).elim, fun hnh => (hnh hH).elim⟩
  · have hrestrict : (P ⊔ Subgroup.zpowers x) ⊓ D ≤ P := by
      rw [sup_inf_assoc_of_le _ hPD, hx.eq_bot, sup_bot_eq]
    exact ⟨⟨(P ⊔ Subgroup.zpowers x, D ⊔ Subgroup.zpowers x),
        sup_le_sup hPD le_rfl, hD.sup hfg⟩, le_sup_left, le_sup_left, hrestrict,
      x, hx', fun _ => hH, fun _ => Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩

private theorem essential_torsion_quotient {A : Type u} [CommGroup A] {B : Subgroup A}
    (hB : ∀ x : A, Disjoint (Subgroup.zpowers x) B → x = 1) :
    IsMulTorsion (A ⧸ B) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B q
  by_cases hx : x = 1
  · subst x
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, by simp⟩
  have hn : ¬ Disjoint (Subgroup.zpowers x) B := fun hd => hx (hB x hd)
  rw [Subgroup.disjoint_def] at hn
  push Not at hn
  obtain ⟨y, hy, hyB, hy1⟩ := hn
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, ?_, ?_⟩
  · intro hk
    exact hy1 (by rw [hk, zpow_zero])
  · rw [← map_zpow]
    exact (QuotientGroup.eq_one_iff _).mpr hyB

/-- Restrict the graph of the e-th power map to the d-torsion. -/
private def powerGraph (A : Type u) [CommGroup A] (d e : ℕ) : Subgroup (A × A) where
  carrier := {z | z.1 ^ d = 1 ∧ z.1 ^ e = z.2}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ ⟨hx, hy⟩ ⟨hu, hv⟩
    change (x * u) ^ d = 1 ∧ (x * u) ^ e = y * v
    change x ^ d = 1 at hx
    change u ^ d = 1 at hu
    change x ^ e = y at hy
    change u ^ e = v at hv
    exact ⟨by rw [mul_pow, hx, hu, one_mul], by rw [mul_pow, hy, hv]⟩
  inv_mem' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x⁻¹ ^ d = 1 ∧ x⁻¹ ^ e = y⁻¹
    change x ^ d = 1 at hx
    change x ^ e = y at hy
    exact ⟨by rw [inv_pow, hx, inv_one], by rw [inv_pow, hy]⟩

/-- On the d-torsion the e-th and (e+d)-th power maps agree. If x has finite
order but x^d ≠ 1, they distinguish x on a larger torsion subgroup. -/
private theorem bounded_exponent {A : Type u} [CommGroup A]
    (hc : Countable (Subgroup (A × A))) (ht : IsMulTorsion A) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : A, x ^ n = 1 := by
  classical
  by_contra h
  let σ := {n : ℕ // 0 < n} × ℕ
  let D (s : σ) := (powMonoidHom (α := A) s.1.val).ker.comap (MonoidHom.fst A A)
  let P (s : σ) := powerGraph A s.1.val s.2
  refine diagonal hc D P (⟨1, Nat.one_pos⟩, 0) ?_
  rintro ⟨⟨d, hd⟩, e⟩ H
  have hn : ¬ ∀ x : A, x ^ d = 1 := fun hf => h ⟨d, hd, hf⟩
  obtain ⟨x, hx⟩ := not_forall.mp hn
  obtain ⟨m, hm, hxm⟩ := (ht x).exists_pow_eq_one
  have hxdm : x ^ (d * m) = 1 := by rw [Nat.mul_comm, pow_mul, hxm, one_pow]
  have hchoose : ∃ j : ℕ, (∀ a : A, a ^ d = 1 → a ^ j = a ^ e) ∧
      (x ^ j = x ^ e ↔ (x, x ^ e) ∉ H) := by
    by_cases hmem : (x, x ^ e) ∈ H
    · refine ⟨e + d, fun a ha => by rw [pow_add, ha, mul_one], ?_⟩
      rw [pow_add]
      exact ⟨fun heq => (hx (mul_left_cancel (heq.trans (mul_one _).symm))).elim,
        fun hno => (hno hmem).elim⟩
    · exact ⟨e, fun _ _ => rfl, fun _ => hmem, fun _ => rfl⟩
  obtain ⟨j, hj, hjx⟩ := hchoose
  have hdm (a : A) (ha : a ^ d = 1) : a ^ (d * m) = 1 := by
    rw [pow_mul, ha, one_pow]
  refine ⟨(⟨d*m, Nat.mul_pos hd hm⟩, j), ?_, ?_, ?_, (x, x^e), hxdm, ?_⟩
  · intro z hz
    exact hdm z.1 hz
  · intro z hz
    change z.1 ^ d = 1 ∧ z.1 ^ e = z.2 at hz
    exact ⟨hdm _ hz.1, (hj _ hz.1).trans hz.2⟩
  · intro z hz
    change (z.1 ^ (d*m) = 1 ∧ z.1 ^ j = z.2) ∧ z.1 ^ d = 1 at hz
    exact ⟨hz.2, (hj _ hz.2).symm.trans hz.1.2⟩
  · exact ⟨fun hm' => hjx.mp hm'.2, fun hn' => ⟨hxdm, hjx.mpr hn'⟩⟩

private theorem finite_prime_exponent {A : Type u} [CommGroup A]
    (hc : Countable (Subgroup A)) {p : ℕ} (hp : p.Prime) (ht : ∀ x : A, x ^ p = 1) :
    Finite A := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨B, hfg, hB⟩ := exists_essential_fg hc
  have htop : B = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 1
    · rw [hx]
      exact B.one_mem
    have hn : ¬ Disjoint (Subgroup.zpowers x) B := fun hd => hx (hB x hd)
    rw [Subgroup.disjoint_def] at hn
    push Not at hn
    obtain ⟨y, hy, hyB, hy1⟩ := hn
    have hcard : Nat.card (Subgroup.zpowers x) = p :=
      (Nat.card_zpowers x).trans (orderOf_eq_prime (ht x) hx)
    have hy' : (⟨y, hy⟩ : Subgroup.zpowers x) ≠ 1 :=
      fun h => hy1 (congrArg Subtype.val h)
    have hx' : (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ∈
        Subgroup.zpowers (⟨y, hy⟩ : Subgroup.zpowers x) :=
      mem_zpowers_of_prime_card hcard hy'
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx'
    have hn' : y ^ n = x := congrArg Subtype.val hn
    rw [← hn']
    exact B.zpow_mem hyB n
  rw [htop] at hfg
  have : Group.FG A := Group.fg_def.mpr hfg
  exact CommGroup.finite_of_fg_isMulTorsion A
    (fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, ht x⟩)

/-- The p-th power map has kernel killed by p and image killed by n/p. -/
private theorem finite_bounded_exponent (n : ℕ) :
    0 < n → ∀ (A : Type u) [CommGroup A], Countable (Subgroup A) →
      (∀ x : A, x ^ n = 1) → Finite A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A _ hc ht
    by_cases hn1 : n = 1
    · subst n
      have : Subsingleton A := ⟨fun x y =>
        (show x = 1 by simpa using ht x).trans (show y = 1 by simpa using ht y).symm⟩
      infer_instance
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    let f : A →* A := powMonoidHom p
    apply f.finite_iff_finite_ker_range.mpr
    constructor
    · refine finite_prime_exponent (countable_subgroup_of_subgroup hc f.ker) hp ?_
      intro x
      exact Subtype.ext (show x.val ^ p = 1 from x.property)
    · refine ih (n / p) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos) f.range
        (countable_subgroup_of_subgroup hc f.range) ?_
      rintro ⟨y, a, rfl⟩
      apply Subtype.ext
      change (a ^ p) ^ (n / p) = 1
      rw [← pow_mul, Nat.mul_div_cancel' hpn, ht]

private theorem fg_of_finite_quotient {A : Type u} [CommGroup A] (B : Subgroup A)
    (hB : B.FG) [Finite (A ⧸ B)] : Group.FG A := by
  classical
  let q := QuotientGroup.mk' B
  let r := Function.surjInv (QuotientGroup.mk'_surjective B)
  let C := Subgroup.closure (Set.range r)
  have hC : C.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_range r⟩
  have htop : B ⊔ C = ⊤ := by
    apply top_unique
    intro x _
    have hx : x / r (q x) ∈ B :=
      QuotientGroup.eq_iff_div_mem.mp
        (Function.surjInv_eq (QuotientGroup.mk'_surjective B) (q x)).symm
    have hr : r (q x) ∈ C := Subgroup.subset_closure (Set.mem_range_self _)
    exact Subgroup.mem_sup.mpr ⟨_, hx, _, hr, div_mul_cancel _ _⟩
  rw [Group.fg_def, ← htop]
  exact hB.sup hC

/-- An abelian group whose square has countably many subgroups is finitely generated. -/
theorem fg_of_countable_square {A : Type u} [CommGroup A]
    (h : Countable (Subgroup (A × A))) : Group.FG A := by
  obtain ⟨B, hfg, hB⟩ := exists_essential_fg (countable_subgroups h)
  have hq := countable_quotient_square h B
  obtain ⟨n, hn, hex⟩ := bounded_exponent hq (essential_torsion_quotient hB)
  have : Finite (A ⧸ B) :=
    finite_bounded_exponent n hn (A ⧸ B) (countable_subgroups hq) hex
  exact fg_of_finite_quotient B hfg

end K1798

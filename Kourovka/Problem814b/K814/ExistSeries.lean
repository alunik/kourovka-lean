import K814.Commutators

namespace K814
open scoped commutatorElement

variable {G : Type} [Group G]

private abbrev Stage (G : Type) [Group G] :=
  {N : Subgroup G // N.Normal ∧ ∀ (x : G) (n : ℕ), 0 < n → x^n ∈ N → x ∈ N}

private def below (C : Set (Stage G)) (x y : G) : Prop :=
  ∀ B ∈ C, y ∈ B.val → x ∈ B.val

private theorem below_total {C : Set (Stage G)} (hc : IsChain (· ≤ ·) C) (x y : G) :
    below C x y ∨ below C y x := by
  by_cases h : below C x y
  · exact Or.inl h
  unfold below at h
  push Not at h
  obtain ⟨B,hB,hy,hx⟩ := h
  refine Or.inr ?_
  intro A hA ha
  rcases hc.total hA hB with hAB | hBA
  · exact (hx ((show A.val ≤ B.val from hAB) ha)).elim
  · exact (show B.val ≤ A.val from hBA) hy

/-- Kill the part of a maximal chain strictly below x. In this quotient,
any isolated normal subgroup inside the normal closure of the image of x
pulls back to a member of the chain, since it is comparable with every stage. -/
private theorem stage_quotient (h : LN G) {C : Set (Stage G)}
    (hc : IsMaxChain (· ≤ ·) C) (sep : ∀ x, below C x 1 → x = 1) (x : G) (hx : x ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (f : G →* Q), LN Q ∧ Function.Surjective f ∧
      (∀ y, f y = 1 ↔ ¬ below C x y) ∧
      ∀ D : Subgroup Q, D.Normal → (∀ N : Subgroup Q, N.Normal → f x ∈ N → D ≤ N) →
        ∀ u v : G, below C u v → (∃ n : ℕ, 0 < n ∧ (f v)^n ∈ D) →
          ∃ n : ℕ, 0 < n ∧ (f u)^n ∈ D := by
  let L : Subgroup G := {
    carrier := {z | ¬ below C x z}
    one_mem' := fun he => hx (sep x he)
    mul_mem' := by
      intro y z hy hz hm
      rcases below_total hc.1 y z with hyz | hzy
      · exact hz (fun H hH hz' => hm H hH (H.val.mul_mem (hyz H hH hz') hz'))
      · exact hy (fun H hH hy' => hm H hH (H.val.mul_mem hy' (hzy H hH hy')))
    inv_mem' := by
      intro z hz hm
      exact hz (fun H hH hz' => hm H hH (H.val.inv_mem hz')) }
  let : L.Normal := by
    constructor
    intro y hy g hm
    exact hy (fun H hH hy' => hm H hH (H.property.1.conj_mem _ hy' g))
  have iso : ∀ (z : G) (n : ℕ), 0 < n → z^n ∈ L → z ∈ L := by
    intro z n hn hz hm
    exact hz (fun H hH hz' => hm H hH (H.property.2 z n hn hz'))
  let f := QuotientGroup.mk' L
  have sur := QuotientGroup.mk'_surjective L
  have hQ := isolated_quotient h L iso
  have eq (y : G) : f y = 1 ↔ ¬ below C x y := QuotientGroup.eq_one_iff y
  refine ⟨G ⧸ L, inferInstance, f, hQ, sur, eq, ?_⟩
  intro D dn le u v huv hp
  obtain ⟨K, kn, _, mem⟩ := normal_isolator hQ D
  have isoK (z : G) (n : ℕ) (hn : 0 < n) (hz : z^n ∈ K.comap f) :
      z ∈ K.comap f := by
    rw [Subgroup.mem_comap, map_pow] at hz
    obtain ⟨m, hm, hm'⟩ := (mem _).mp hz
    exact (mem _).mpr ⟨n*m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩
  let A : Stage G := ⟨K.comap f, kn.comap f, isoK⟩
  have compat (B : Stage G) (hB : B ∈ C) (_ : A ≠ B) : A ≤ B ∨ B ≤ A := by
    by_cases hxB : x ∈ B.val
    · left
      have hker : f.ker ≤ B.val := by
        intro y hy
        exact ((below_total hc.1 x y).resolve_left ((eq y).mp hy)) B hB hxB
      have bound : D ≤ B.val.map f :=
        le _ (B.property.1.map f sur) (Subgroup.mem_map_of_mem f hxB)
      change K.comap f ≤ B.val
      intro z hz
      obtain ⟨n, hn, he⟩ := (mem (f z)).mp hz
      apply B.property.2 z n hn
      have hzB : z^n ∈ (B.val.map f).comap f := by
        rw [Subgroup.mem_comap, map_pow]
        exact bound he
      rwa [Subgroup.comap_map_eq_self hker] at hzB
    · right
      change B.val ≤ K.comap f
      intro z hz
      have he : f z = 1 := (eq z).mpr (fun hzx => hxB (hzx B hB hz))
      rw [Subgroup.mem_comap, he]
      exact K.one_mem
  have ha : A ∈ C := by
    rw [hc.2 (hc.1.insert compat) (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  exact (mem _).mp (huv A ha ((mem _).mpr hp))

private theorem stage_central (h : LN G) {C : Set (Stage G)}
    (hc : IsMaxChain (· ≤ ·) C) (sep : ∀ x, below C x 1 → x = 1) (x y : G) (hx : x ≠ 1) :
    ¬ below C x ⁅x,y⁆ := by
  obtain ⟨Q, _, f, hQ, _, eq, sat⟩ := stage_quotient h hc sep x hx
  have bound (N : Subgroup Q) (hn : N.Normal) (hxN : f x ∈ N) : deviations (f x) ≤ N := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨z, rfl⟩
    change ⁅f x,z⁆ ∈ N
    rw [commutatorElement_def, mul_assoc (f x) z, mul_assoc (f x)]
    exact N.mul_mem hxN (hn.conj_mem _ (N.inv_mem hxN) z)
  intro he
  obtain ⟨n,hn,hp⟩ := sat (deviations (f x)) inferInstance bound x ⁅x,y⁆ he
    ⟨1, Nat.one_pos, by rw [pow_one, map_commutatorElement]; exact mem_deviations _ _⟩
  exact ((eq x).mp (trivial_of_deviations hQ hn hp)) (fun _ _ h' => h')

private theorem stage_rank_one (h : LN G) {C : Set (Stage G)}
    (hc : IsMaxChain (· ≤ ·) C) (sep : ∀ x, below C x 1 → x = 1)
    (x y : G) (hx : x ≠ 1) (hxy : below C x y) (hyx : below C y x) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ ¬ below C x (x^m*y^n) := by
  obtain ⟨Q, _, f, hQ, sur, eq, sat⟩ := stage_quotient h hc sep x hx
  have cent : f x ∈ Subgroup.center Q := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    obtain ⟨a, rfl⟩ := sur z
    symm
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (eq _).mpr (stage_central h hc sep x a hx)
  have norm : (Subgroup.zpowers (f x)).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr cent)
  obtain ⟨n, hn, hp⟩ := sat _ norm (fun _ _ hz => Subgroup.zpowers_le.mpr hz) y x hyx
    ⟨1, Nat.one_pos, by rw [pow_one]; exact Subgroup.mem_zpowers _⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hp
  have hm0 : m ≠ 0 := by
    intro he
    let : IsMulTorsionFree Q := hQ.1
    rw [he, zpow_zero] at hm
    exact (eq y).mp ((pow_eq_one_iff_left hn.ne').mp hm.symm) hxy
  refine ⟨-m, (n : ℤ), neg_ne_zero.mpr hm0, Int.natCast_ne_zero.mpr hn.ne', (eq _).mp ?_⟩
  rw [map_mul, map_zpow, map_zpow, zpow_neg, zpow_natCast, hm, inv_mul_cancel]

/-- A maximal chain of isolated normal subgroups realizes an isolated
central series with rank-one jumps, including for uncountable groups. -/
theorem series_of_ln (h : LN G) : ∃ r : G → G → Prop, ISeries r := by
  let : IsMulTorsionFree G := h.1
  have iso (x : G) (n : ℕ) (hn : 0 < n) (hx : x^n ∈ (⊥ : Subgroup G)) :
      x ∈ (⊥ : Subgroup G) := by
    rwa [Subgroup.mem_bot, pow_eq_one_iff_left hn.ne', ← Subgroup.mem_bot] at hx
  let O : Stage G := ⟨⊥, inferInstance, iso⟩
  obtain ⟨C, hc, hb⟩ := (show IsChain (· ≤ ·) ({O} : Set (Stage G)) from
    IsChain.singleton).exists_maxChain
  have sep (x : G) (hx : below C x 1) : x = 1 :=
    Subgroup.mem_bot.mp (hx O (hb (Set.mem_singleton _)) (O.val.one_mem))
  refine ⟨below C, ?_, ?_, below_total hc.1, ?_, sep, ?_, ?_, ?_,
    stage_central h hc sep, stage_rank_one h hc sep⟩
  · exact fun _ _ _ hx => hx
  · exact fun {_ _ _} hxy hyz B hb hz => hxy B hb (hyz B hb hz)
  · exact fun _ B _ _ => B.val.one_mem
  · exact fun {_ _ _} hx hy B hb hz => B.val.mul_mem (hx B hb hz) (hy B hb hz)
  · exact fun _ B _ hx => B.val.inv_mem hx
  · exact fun x n hn B _ hx => B.property.2 x n hn hx

theorem all_series : SeriesExistence := by
  intro G _ _ h
  exact series_of_ln h

end K814

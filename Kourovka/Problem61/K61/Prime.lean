import K61.Defs

/-! A finite separation criterion using conjugation on prime-power elements. -/

namespace K61

universe u

variable {G : Type u} [Group G]

/-- For every abelian extension of a cyclic subgroup by a group of prime
order, the cyclic subgroup occurs as the stabilizer of a prime-power point. -/
def PrimeTest (H K : Subgroup G) : Prop :=
  H ≤ K ∧ ∀ (x : H) (A : Subgroup G), Subgroup.zpowers (x : G) ≤ A → A ≤ H →
    (∀ a ∈ A, ∀ b ∈ A, Commute a b) →
    Nat.Prime ((Subgroup.zpowers (x : G)).relIndex A) →
    ∃ k : K, IsPrimePow (orderOf (k : G)) ∧
      ∀ a ∈ A, (Commute a (k : G) ↔ a ∈ Subgroup.zpowers (x : G))

/-- Bézout's identity recovers a centralizing element from two coprime powers. -/
private theorem commute_of_coprime_powers {a b : ℕ} (hab : Nat.Coprime a b)
    {h k : G} (ha : Commute h (k ^ a)) (hb : Commute h (k ^ b)) : Commute h k := by
  have hid : (k ^ a) ^ (Nat.gcdA a b) * (k ^ b) ^ (Nat.gcdB a b) = k := by
    rw [← zpow_natCast, ← zpow_natCast k b, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one, zpow_one]
  exact hid ▸ (ha.zpow_right (Nat.gcdA a b)).mul_right (hb.zpow_right (Nat.gcdB a b))

/-- Split a separating witness into coprime powers, retaining one which
still separates. The induction parameter can be any positive exponent
annihilating the current witness. -/
private theorem primary_separator (K : Subgroup G) (x h : G) (n : ℕ) :
    0 < n → ∀ k : K, (k : G) ^ n = 1 → Commute x (k : G) → ¬Commute h (k : G) →
      ∃ y : K, IsPrimePow (orderOf (y : G)) ∧ Commute x (y : G) ∧ ¬Commute h (y : G) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun hn => (Nat.lt_irrefl 0 hn).elim
  | one =>
    intro _ k hk _ hh
    rw [pow_one] at hk
    exact (hh (hk.symm ▸ Commute.one_right h)).elim
  | prime_pow p n hp hn =>
    intro _ k hk hx hh
    refine ⟨k, (hp.isPrimePow.pow hn.ne').dvd (orderOf_dvd_of_pow_eq_one hk) ?_, hx, hh⟩
    intro ho
    exact hh ((orderOf_eq_one_iff.mp ho).symm ▸ Commute.one_right h)
  | coprime a b ha hb hab iha ihb =>
    intro _ k hk hx hh
    by_cases hka : Commute h ((k : G) ^ a)
    · refine iha (Nat.lt_trans Nat.zero_lt_one ha) (k ^ b) ?_ (hx.pow_right b) ?_
      · rw [mul_comm, pow_mul] at hk
        exact hk
      · exact fun hkb => hh (commute_of_coprime_powers hab hka hkb)
    · refine ihb (Nat.lt_trans Nat.zero_lt_one hb) (k ^ a) ?_ (hx.pow_right a) hka
      rw [pow_mul] at hk
      exact hk

/-- In a prime-index interval, any intermediate proper subgroup is the
lower endpoint. -/
private theorem prime_interval {C D A : Subgroup G} (hCD : C ≤ D) (hDA : D ≤ A)
    (hproper : ¬ A ≤ D) (hp : Nat.Prime (C.relIndex A)) : D ≤ C := by
  have he : D.relIndex A = C.relIndex A :=
    ((Nat.dvd_prime hp).mp (Subgroup.relIndex_dvd_of_le_left A hCD)).resolve_left
      (mt Subgroup.relIndex_eq_one.mp hproper)
  have hm := C.relIndex_mul_relIndex D A hCD hDA
  rw [he, mul_eq_right₀ hp.ne_zero] at hm
  exact Subgroup.relIndex_eq_one.mp hm

private theorem sep_implies_prime (H K : Subgroup G) [Finite K] (hs : Sep H K) :
    PrimeTest H K := by
  refine ⟨hs.1, ?_⟩
  intro x A hCA hAH _ hp
  obtain ⟨h, hhA, hhC⟩ := IsConcreteLE.not_le_iff_exists.mp
    (mt Subgroup.relIndex_eq_one.mpr hp.ne_one)
  obtain ⟨k, hxk, hhk⟩ := hs.2 x ⟨h, hAH hhA⟩ hhC
  obtain ⟨y, hy, hxy, hhy⟩ := primary_separator K (x : G) h (orderOf k) (orderOf_pos k) k
    (by rw [← Subgroup.orderOf_coe, pow_orderOf_eq_one]) hxk hhk
  let Z := Subgroup.centralizer ({(y : G)} : Set G)
  have hCZ : Subgroup.zpowers (x : G) ≤ Z :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr hxy)
  have hproper : ¬ A ≤ A ⊓ Z :=
    fun hle => hhy (Subgroup.mem_centralizer_singleton_iff.mp (hle hhA).2)
  have hle := prime_interval (le_inf hCA hCZ) inf_le_left hproper hp
  refine ⟨y, hy, fun a ha => ⟨fun hc => hle ⟨ha, Subgroup.mem_centralizer_singleton_iff.mpr hc⟩,
    fun hac => Subgroup.mem_centralizer_singleton_iff.mp (hCZ hac)⟩⟩

/-- Lift a subgroup of prime order in the quotient of a finite abelian
group to a subgroup of the ambient group. -/
private theorem exists_prime_interval (C B : Subgroup G) [Finite B] [IsMulCommutative B]
    (hCB : C ≤ B) (hBC : ¬ B ≤ C) :
    ∃ A : Subgroup G, C ≤ A ∧ A ≤ B ∧ Nat.Prime (C.relIndex A) := by
  let D := C.comap B.subtype
  have hcard : Nat.card (B ⧸ D) ≠ 1 :=
    show C.relIndex B ≠ 1 from mt Subgroup.relIndex_eq_one.mp hBC
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd hcard
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p hdiv
  let π := QuotientGroup.mk' D
  let E := Subgroup.zpowers t
  let F := E.comap π
  have hker : π.ker = D := QuotientGroup.ker_mk' D
  have him : F.map π = E := by
    apply Subgroup.map_comap_eq_self
    rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective D)]
    exact le_top
  refine ⟨F.map B.subtype, ?_, Subgroup.map_subtype_le F, ?_⟩
  · intro c hc
    let b : B := ⟨c, hCB hc⟩
    have hb : b ∈ π.ker := hker.symm ▸ (show b ∈ D from hc)
    refine Subgroup.mem_map.mpr ⟨b, Subgroup.mem_comap.mpr ?_, rfl⟩
    rw [MonoidHom.mem_ker.mp hb]
    exact E.one_mem
  · have hindex : C.relIndex (F.map B.subtype) = p := calc
      C.relIndex (F.map B.subtype) = D.relIndex F := (C.relIndex_comap B.subtype F).symm
      _ = π.ker.relIndex F := congrArg (fun L => Subgroup.relIndex L F) hker.symm
      _ = Nat.card (F.map π) := F.relIndex_ker π
      _ = Nat.card E := by rw [him]
      _ = orderOf t := Nat.card_zpowers t
      _ = p := ht
    exact hindex.symm ▸ hp

private theorem prime_implies_sep (H K : Subgroup G) [Finite H] (htest : PrimeTest H K) :
    Sep H K := by
  refine ⟨htest.1, ?_⟩
  intro x h hh
  by_cases hcomm : Commute (h : G) (x : G)
  · let B := Subgroup.closure ({(h : G), (x : G)} : Set G)
    have hhB : (h : G) ∈ B := Subgroup.subset_closure (by simp)
    have hxB : (x : G) ∈ B := Subgroup.subset_closure (by simp)
    have hBH : B ≤ H := (Subgroup.closure_le H).mpr
      (Set.insert_subset h.property (Set.singleton_subset_iff.mpr x.property))
    let _ : Finite B := Finite.of_injective (Subgroup.inclusion hBH)
      (Subgroup.inclusion_injective hBH)
    let _ : IsMulCommutative B := Subgroup.isMulCommutative_closure
      (Set.pairwise_pair.mpr fun _ => ⟨hcomm, hcomm.symm⟩)
    obtain ⟨A, hCA, hAB, hp⟩ := exists_prime_interval (Subgroup.zpowers (x : G)) B
      (Subgroup.zpowers_le.mpr hxB) (fun hBC => hh (hBC hhB))
    have hAcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b :=
      fun a ha b hb => congrArg B.subtype
        (mul_comm' (⟨a, hAB ha⟩ : B) (⟨b, hAB hb⟩ : B))
    obtain ⟨k, _, hstab⟩ := htest.2 x A hCA (hAB.trans hBH) hAcomm hp
    have hxk := (hstab (x : G) (hCA (Subgroup.mem_zpowers (x : G)))).mpr
      (Subgroup.mem_zpowers (x : G))
    refine ⟨k, hxk, ?_⟩
    intro hhk
    have hBZ : B ≤ Subgroup.centralizer ({(k : G)} : Set G) := by
      apply (Subgroup.closure_le _).mpr
      exact Set.insert_subset (Subgroup.mem_centralizer_singleton_iff.mpr hhk)
        (Set.singleton_subset_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mpr hxk))
    apply hp.ne_one
    exact Subgroup.relIndex_eq_one.mpr fun a ha =>
      (hstab a ha).mp (Subgroup.mem_centralizer_singleton_iff.mp (hBZ (hAB ha)))
  · exact ⟨⟨x, htest.1 x.property⟩, Commute.refl _, hcomm⟩

/-- For finite stages, the prime-power point-stabilizer test is equivalent
to the separation condition. -/
theorem sep_iff_prime (H K : Subgroup G) [Finite H] [Finite K] :
    Sep H K ↔ PrimeTest H K :=
  ⟨sep_implies_prime H K, prime_implies_sep H K⟩

end K61

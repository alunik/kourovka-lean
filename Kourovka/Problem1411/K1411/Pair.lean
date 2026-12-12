import Mathlib

namespace K1411

/-- A subgroup containing lifts of all the basis vectors maps onto the direct sum. -/
private theorem pair_image {G : Type} [Group G] (C : Subgroup G)
    (d : G → ℕ →₀ ℤ) (dm : ∀ a b, d (a * b) = d a + d b)
    (d1 : d 1 = 0) (di : ∀ a, d (a⁻¹) = -d a)
    (lift : ∀ i : ℕ, ∃ a ∈ C, d a = Finsupp.single i 1)
    (v : ℕ →₀ ℤ) : ∃ a ∈ C, d a = v := by
  let I : AddSubgroup (ℕ →₀ ℤ) :=
    { carrier := {w | ∃ a ∈ C, d a = w}
      zero_mem' := ⟨1, C.one_mem, d1⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, C.mul_mem ha hb, dm a b⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, C.inv_mem ha, di a⟩ }
  change v ∈ I
  induction v using Finsupp.induction with
  | zero => exact I.zero_mem
  | single_add i z f _ _ ih =>
    apply I.add_mem _ ih
    have hi : Finsupp.single i 1 ∈ I := lift i
    simpa [Finsupp.smul_single] using I.zsmul_mem hi z

/-- A common divisor in one coordinate obstructs generation, even relative to E. -/
private theorem pair_obstruction {G : Type} [Group G] (E : Subgroup G)
    (d : G → ℕ →₀ ℤ) (dm : ∀ a b, d (a * b) = d a + d b)
    (dz : ∀ a ∈ E, d a = 0) (di : ∀ a, d (a⁻¹) = -d a)
    (x : ℕ → G) (dx : ∀ i, d (x i) = Finsupp.single i 1)
    (T : Set G) (i : ℕ) (m : ℤ) (hm : ¬ m ∣ 1)
    (ht : ∀ a ∈ T, m ∣ d a i) : E ⊔ Subgroup.closure T ≠ ⊤ := by
  let D : Subgroup G :=
    { carrier := {a | m ∣ d a i}
      one_mem' := by simp [dz 1 E.one_mem]
      mul_mem' := by
        intro a b ha hb
        change m ∣ d (a * b) i
        rw [dm, Finsupp.add_apply]
        exact dvd_add ha hb
      inv_mem' := by
        intro a ha
        change m ∣ d (a⁻¹) i
        rw [di, Finsupp.neg_apply]
        exact dvd_neg.mpr ha }
  have hle : E ⊔ Subgroup.closure T ≤ D := by
    refine sup_le ?_ ((Subgroup.closure_le D).mpr ht)
    intro a ha
    change m ∣ d a i
    simp [dz a ha]
  intro htop
  rw [htop] at hle
  have hx : m ∣ d (x i) i := hle (Subgroup.mem_top (x i))
  exact hm (by simpa [dx] using hx)

/-- Pair each lift with the same right-hand correction at exponents two and three.
Their quotient recovers the lift, while their coordinates separate them modulo
three and two respectively. -/
theorem paired {G : Type} [Group G] [Countable G] (E H : Subgroup G)
    (he : E ⊔ H = ⊤) (d : G → ℕ →₀ ℤ)
    (dm : ∀ a b, d (a * b) = d a + d b) (dz : ∀ a ∈ E, d a = 0)
    (lift : ∀ i : ℕ, ∃ a ∈ H, d a = Finsupp.single i 1) :
    ∃ A : Set G, Subgroup.closure A = H ∧ E ⊔ Subgroup.closure A = ⊤ ∧
      (∀ a ∈ A, E ⊔ Subgroup.closure (A \ {a}) ≠ ⊤) ∧
      (∀ T : Set G, E ⊔ Subgroup.closure T = ⊤ → T.Infinite) := by
  classical
  have d1 : d 1 = 0 := dz 1 E.one_mem
  have di : ∀ a, d (a⁻¹) = -d a := by
    intro a
    apply eq_neg_of_add_eq_zero_left
    rw [← dm, inv_mul_cancel, d1]
  choose x hx dx using lift
  let K : Set G := {a | a ∈ H ∧ d a = 0}
  obtain ⟨h, hh⟩ := (Set.to_countable K).exists_eq_range ⟨1, H.one_mem, d1⟩
  have hk (i : ℕ) : h i ∈ H ∧ d (h i) = 0 := by
    change h i ∈ K
    rw [hh]
    exact ⟨i, rfl⟩
  let p (i : ℕ) := x i ^ 2 * h i
  let q (i : ℕ) := x i ^ 3 * h i
  let A := Set.range p ∪ Set.range q
  let C := Subgroup.closure A
  have hp (i : ℕ) : p i ∈ C := Subgroup.subset_closure (k := A) (Or.inl ⟨i, rfl⟩)
  have hq (i : ℕ) : q i ∈ C := Subgroup.subset_closure (k := A) (Or.inr ⟨i, rfl⟩)
  have cx (i : ℕ) : x i ∈ C := by
    have eq : q i * (p i)⁻¹ = x i := by unfold p q; group
    exact eq ▸ C.mul_mem (hq i) (C.inv_mem (hp i))
  have ch (i : ℕ) : h i ∈ C := by
    simpa [p] using C.mul_mem (C.inv_mem (C.pow_mem (cx i) 2)) (hp i)
  have cle : C ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact H.mul_mem (H.pow_mem (hx i) 2) (hk i).1
    · exact H.mul_mem (H.pow_mem (hx i) 3) (hk i).1
  have hc : C = H := by
    apply le_antisymm cle
    intro a ha
    obtain ⟨b, hb, db⟩ := pair_image C d dm d1 di (fun i => ⟨x i, cx i, dx i⟩) (d a)
    have hk' : b⁻¹ * a ∈ K := by
      refine ⟨H.mul_mem (H.inv_mem (cle hb)) ha, ?_⟩
      rw [dm, di, db, neg_add_cancel]
    rw [hh] at hk'
    obtain ⟨i, hi⟩ := hk'
    have hba : b⁻¹ * a ∈ C := hi ▸ ch i
    simpa using C.mul_mem hb hba
  have dp (j i : ℕ) : d (p j) i = if j = i then 2 else 0 := by
    simp [p, pow_succ, dm, dx, (hk j).2, Finsupp.single_apply]
    split <;> norm_num
  have dq (j i : ℕ) : d (q j) i = if j = i then 3 else 0 := by
    simp [q, pow_succ, dm, dx, (hk j).2, Finsupp.single_apply]
    split <;> norm_num
  have bad := pair_obstruction E d dm dz di x dx
  refine ⟨A, hc, ?_, ?_, ?_⟩
  · change E ⊔ C = ⊤
    rw [hc, he]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · apply bad _ i 3 (by norm_num)
      rintro _ ⟨(⟨j, rfl⟩ | ⟨j, rfl⟩), hne⟩
      · have hji : j ≠ i := by rintro rfl; exact hne rfl
        simp [dp, hji]
      · rw [dq]
        split <;> simp
    · apply bad _ i 2 (by norm_num)
      rintro _ ⟨(⟨j, rfl⟩ | ⟨j, rfl⟩), hne⟩
      · rw [dp]
        split <;> simp
      · have hji : j ≠ i := by rintro rfl; exact hne rfl
        simp [dq, hji]
  · intro T htop hfin
    have hf : (⋃ a ∈ T, ((d a).support : Set ℕ)).Finite :=
      hfin.biUnion fun a _ => (d a).support.finite_toSet
    obtain ⟨i, hi⟩ := hf.exists_notMem
    refine bad T i 2 (by norm_num) ?_ htop
    intro a ha
    have hzero : d a i = 0 := by
      by_contra hne
      exact hi (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, Finsupp.mem_support_iff.mpr hne⟩⟩)
    simp [hzero]

end K1411

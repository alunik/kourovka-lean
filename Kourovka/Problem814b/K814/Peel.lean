import K814.Numbering
import K814.Isolate

/-! # The top nonempty jump of a finitely generated isolated rank-one series -/

namespace K814
open Subgroup

/-- A common nonzero power of all generators lies in the chosen cyclic
subgroup. The resulting injective power map proves cyclicity. -/
private theorem cyclic_of_rank_one {Q : Type} [Group Q] [fg : Group.FG Q]
    [IsMulTorsionFree Q] (comm : ∀ x y : Q, Commute x y)
    (a : Q) (rank : ∀ x : Q, ∃ m : ℤ, m ≠ 0 ∧ x ^ m ∈ zpowers a) :
    IsCyclic Q := by
  have uniform (S : Set Q) (hS : S.Finite) :
      ∃ m : ℤ, m ≠ 0 ∧ ∀ x ∈ S, x ^ m ∈ zpowers a := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun _ hx => hx.elim⟩
    | @insert x S _ _ ih =>
      obtain ⟨m, hm, hmS⟩ := ih
      obtain ⟨k, hk, hx⟩ := rank x
      refine ⟨m*k, mul_ne_zero hm hk, ?_⟩
      rintro y (rfl | hy)
      · rw [mul_comm, zpow_mul]
        exact (zpowers a).zpow_mem hx _
      · rw [zpow_mul]
        exact (zpowers a).zpow_mem (hmS y hy) _
  obtain ⟨S, hgen, hfin⟩ := Group.fg_iff.mp fg
  obtain ⟨m, hm, hs⟩ := uniform S hfin
  let f : Q →* Q := {
    toFun := fun x => x ^ m
    map_one' := one_zpow _
    map_mul' := fun x y => (comm x y).mul_zpow m }
  have sub : closure S ≤ (zpowers a).comap f := (closure_le _).mpr (fun x hx => hs x hx)
  rw [hgen] at sub
  let g := f.codRestrict (zpowers a) fun x => sub (mem_top x)
  exact isCyclic_of_injective g
    (fun x y he => (comm x y).eq_of_zpow_eq_zpow hm (congrArg Subtype.val he))

/-- Quotienting out all lower levels yields a surjection to the integers. -/
theorem peel {G : Type} [Group G] [Group.FG G] (h : LN G)
    {r : G → G → Prop} (s : ISeries r) {n : ℕ} {w : G → ℕ}
    (hw : Indexing r (n+1) w) (hn : ∃ x, w x = n+1) :
    ∃ (f : G →* Multiplicative ℤ) (x : G), f x = Multiplicative.ofAdd 1 ∧
      ∀ y, f y = 1 ↔ w y ≤ n := by
  obtain ⟨a, ha⟩ := hn
  have a1 : a ≠ 1 := fun he => by have := (hw.zero a).mpr he; omega
  let N : Subgroup G := {
    carrier := {x | w x ≤ n}
    one_mem' := ((hw.zero 1).mpr rfl).le.trans (Nat.zero_le _)
    mul_mem' := by
      intro x y hx hy
      rcases s.total x y with xy | yx
      · exact ((hw.level _ _).mp (s.mul xy (s.refl y))).trans hy
      · exact ((hw.level _ _).mp (s.mul (s.refl x) yx)).trans hx
    inv_mem' := fun {x} hx => ((hw.level _ _).mp (s.inv x)).trans hx }
  have drop (x y : G) : x * y * x⁻¹ * y⁻¹ ∈ N := by
    by_cases hx : x = 1
    · simp [hx]
    have lt := lt_of_not_ge (mt (hw.level _ _).mpr (s.central x y hx))
    exact Nat.le_of_lt_succ (lt.trans_le (hw.bounded x))
  have : N.Normal := by
    constructor
    intro x hx y
    simpa [mul_assoc] using N.mul_mem (drop y x) hx
  have iso (x : G) (m : ℕ) (hm : 0 < m) (hx : x ^ m ∈ N) : x ∈ N :=
    ((hw.level _ _).mp (s.iso x m hm)).trans hx
  let f := QuotientGroup.mk' N
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective N
  have ker (x : G) : f x = 1 ↔ w x ≤ n := QuotientGroup.eq_one_iff (N := N) x
  have : IsMulTorsionFree (G ⧸ N) := (isolated_quotient h N iso).1
  have : Group.FG (G ⧸ N) := Group.fg_of_surjective sur
  have comm (x y : G ⧸ N) : Commute x y := by
    obtain ⟨u, rfl⟩ := sur x
    obtain ⟨v, rfl⟩ := sur y
    have he : f (u*v*u⁻¹*v⁻¹) = 1 := (ker _).mpr (drop u v)
    simp only [map_mul, map_inv] at he
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)
  have rank (q : G ⧸ N) : ∃ m : ℤ, m ≠ 0 ∧ q ^ m ∈ zpowers (f a) := by
    obtain ⟨x, rfl⟩ := sur q
    by_cases hx : f x = 1
    · exact ⟨1, one_ne_zero, by rw [hx, one_zpow]; exact (zpowers _).one_mem⟩
    have top : w x = n+1 := by
      have hx' := mt (ker x).mpr hx
      have := hw.bounded x
      omega
    obtain ⟨k, m, _, hm, small⟩ := s.rankOne a x a1
      ((hw.level _ _).mpr (ha.trans top.symm).le) ((hw.level _ _).mpr (top.trans ha.symm).le)
    have he : f (a ^ k * x ^ m) = 1 := by
      apply (ker _).mpr
      have lt := lt_of_not_ge (mt (hw.level _ _).mpr small)
      omega
    rw [map_mul, map_zpow, map_zpow] at he
    exact ⟨m, hm, mem_zpowers_iff.mpr ⟨-k, by rw [zpow_neg]; exact inv_eq_of_mul_eq_one_right he⟩⟩
  have : IsCyclic (G ⧸ N) := cyclic_of_rank_one comm (f a) rank
  have nz : f a ≠ 1 := fun he => by have := (ker a).mp he; omega
  have : Infinite (G ⧸ N) :=
    Infinite.of_injective (fun z : ℤ => f a ^ z) (IsMulTorsionFree.zpow_right_injective nz)
  let e := (intCyclicMulEquiv (G := G ⧸ N)).symm
  obtain ⟨x, hx⟩ := (e.surjective.comp sur) (Multiplicative.ofAdd 1)
  refine ⟨e.toMonoidHom.comp f, x, hx, fun y => ?_⟩
  change e (f y) = 1 ↔ w y ≤ n
  rw [← ker, ← e.injective.eq_iff, map_one]

end K814

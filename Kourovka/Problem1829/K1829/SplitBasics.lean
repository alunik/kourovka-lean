import K1829.Defs

set_option autoImplicit false
namespace K1829.Split
open Subgroup

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

theorem prime_index [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M.index.Prime := by
  let s : Set (Subgroup G) := {M | M.Normal ∧ M ≠ ⊤}
  obtain ⟨M, hm, hmax⟩ := (Set.toFinite s).exists_maximal
    (show s.Nonempty from ⟨⊥, inferInstance, bot_ne_top⟩)
  have hM : M.Normal := hm.1
  have hne : M ≠ ⊤ := hm.2
  let f := QuotientGroup.mk' M
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hker : f.ker = M := QuotientGroup.ker_mk' M
  have hnt : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hne
  have hs : IsSimpleGroup (G ⧸ M) := by
    constructor
    intro D hd
    by_cases h : D.comap f = ⊤
    · right
      apply top_unique
      intro y _
      obtain ⟨x,rfl⟩ := hf y
      exact show x ∈ D.comap f from h.symm ▸ Subgroup.mem_top x
    · left
      have hle : M ≤ D.comap f := le_trans hker.ge (Subgroup.ker_le_comap f D)
      have hm' := hmax (show D.comap f ∈ s from ⟨hd.comap f,h⟩) hle
      apply bot_unique
      intro y hy
      obtain ⟨x,rfl⟩ := hf y
      exact (QuotientGroup.eq_one_iff x).mpr (hm' hy)
  have hq : Group.IsSolvable (G ⧸ M) := Group.isSolvable_of_surjective hf
  have hc : ∀ x y : G ⧸ M, x * y = y * x := IsSimpleGroup.comm_iff_isSolvable.mpr hq
  letI : CommGroup (G ⧸ M) := { (inferInstance : Group (G ⧸ M)) with mul_comm := hc }
  exact ⟨M, hM, by rw [M.index_eq_card]; exact IsSimpleGroup.prime_card (α := G ⧸ M)⟩

theorem minimal_pgroup {M : Subgroup G} [M.Normal] (hne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≤ M → N ≠ ⊥ → N = M) :
    (∃ q : ℕ, q.Prime ∧ IsPGroup q M) ∧ ∀ v w : M, Commute v w := by
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hne
  have hb : ⁅M, M⁆ = ⊥ := by
    by_contra hh
    exact hlt.ne (hmin _ (inferInstance) hlt.le hh)
  have hc : ∀ x ∈ M, ∀ y ∈ M, Commute x y := by
    intro x hx y hy
    exact Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb hy) x hx
  refine ⟨?_, fun x y => Subtype.ext (hc x x.property y y.property).eq⟩
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show Nat.card M ≠ 1 from fun h =>
    hne (Subgroup.card_eq_one.mp h))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' q hqd
  let N : Subgroup G := {
    carrier := {x | x ∈ M ∧ x ^ q = 1}
    one_mem' := ⟨M.one_mem, one_pow _⟩
    mul_mem' := by
      intro x y hx hy
      exact ⟨M.mul_mem hx.1 hy.1, by rw [(hc x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
    inv_mem' := by
      intro x hx
      exact ⟨M.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hn : N.Normal := by
    constructor
    intro x hx g
    refine ⟨Subgroup.Normal.conj_mem x hx.1 g, ?_⟩
    change (MulAut.conj g x) ^ q = 1
    rw [← map_pow, hx.2, map_one]
  have hzn : (z : G) ∈ N := by
    refine ⟨z.property, ?_⟩
    have hzq : z ^ q = 1 := hz ▸ pow_orderOf_eq_one z
    exact congrArg M.subtype hzq
  have hnb : N ≠ ⊥ := by
    intro he
    have hz1 : z = 1 := Subtype.ext ((Subgroup.eq_bot_iff_forall N).mp he _ hzn)
    exact hq.ne_one (hz.symm.trans (orderOf_eq_one_iff.mpr hz1))
  have he := hmin N hn (fun _ h => h.1) hnb
  refine ⟨q, hq, isPGroup_iff_pow_pow_eq_one.mpr ?_⟩
  intro x
  have hx : (x : G) ∈ N := he.symm ▸ x.property
  exact ⟨1, by rw [pow_one]; exact Subtype.ext hx.2⟩

end K1829.Split

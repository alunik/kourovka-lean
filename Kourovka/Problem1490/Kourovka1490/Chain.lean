import Kourovka1490.Commute
import Kourovka1490.ExcessBracket
import Kourovka1489.GradedKernels

namespace Kourovka1490.Gap
open Kourovka1489 Kourovka1489.Graded Kourovka1490.Excess
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G] {x z : G} {e : ℕ → G}
  {p i b M k : ℕ} {a : ZMod p}

theorem make_chain (hp : p.Prime) (hg : IsPGroup p G)
    (hb : b ≤ M) (hc : M < Group.nilpotencyClass G)
    (hw : ∀ i, b ≤ i → i ≤ M → width G p i = 1)
    (hx : ∀ i, i < M → x ∉ transitionKernel G i) :
    ∃ e : ℕ → G, (∀ i, b ≤ i → i ≤ M → Line p e i) ∧
      (∀ i, b ≤ i → e (i+1) = ⁅e i,x⁆) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  obtain ⟨v,hv,hn⟩ : ∃ v ∈ gamma G b, v ∉ gamma G (b+1) := by
    by_contra! he
    exact (gamma_lt G (hb.trans_lt hc)).not_ge (fun y hy => he y hy)
  let f := fun g : G => ⁅g,x⁆
  let E : ℕ → G := fun i => f^[i-b] v
  have step (i : ℕ) (hi : b ≤ i) : E (i+1) = ⁅E i,x⁆ := by
    unfold E
    rw [show i+1-b = i-b+1 by omega, Function.iterate_succ_apply'] <;> rfl
  refine ⟨E,?_,step⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    have he : E b = v := by simp [E]
    exact ⟨hw b le_rfl hb,by rwa [he],by rwa [he]⟩
  | succ i hi ih =>
    intro hi'
    have hl := ih (by omega)
    refine ⟨hw _ (by omega) hi',?_,?_⟩
    · rw [step i hi]
      exact Subgroup.commutator_mem_commutator hl.mem (Subgroup.mem_top x)
    · rw [step i hi]
      intro hzero
      apply hx i hi'
      intro y hy
      rw [← commutatorElement_inv]
      exact (gamma G (i+2)).inv_mem (LongPower.transition_of_mem hp hg hl.single x
        hl.mem hl.out (by rw [← commutatorElement_inv]; exact (gamma G (i+2)).inv_mem hzero) y hy)

theorem chain_le (hp : p.Prime) (hg : IsPGroup p G)
    (hl : ∀ j, i ≤ j → j < M → Line p e j)
    (hs : ∀ j, i ≤ j → e (j+1) = ⁅e j,x⁆)
    (H : Subgroup G) (hm : gamma G M ≤ H) (hx : x ∈ H)
    (he : e i ∈ H) : gamma G i ≤ H := by
  have hin (j : ℕ) (hj : i ≤ j) : e j ∈ H := by
    induction j, hj using Nat.le_induction with
    | base => exact he
    | succ j hj ih =>
      rw [hs _ hj, commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem ih hx) (H.inv_mem ih)) (H.inv_mem hx)
  have aux (s : ℕ) : ∀ j, i ≤ j → M ≤ j+s → gamma G j ≤ H := by
    induction s with
    | zero =>
      intro j _ hj
      exact (LongPower.gamma_anti G (show M ≤ j by omega)).trans hm
    | succ s ih =>
      intro j hj hjs
      by_cases hlt : j < M
      · have lj := hl j hj hlt
        exact LongPower.le_of_singleton hp hg lj.single H (ih (j+1) (by omega) (by omega))
          lj.mem lj.out (hin _ hj)
      · exact (LongPower.gamma_anti G (by omega : M ≤ j)).trans hm
  exact aux M i le_rfl (by omega)

theorem chain_order (hp : p.Prime) (hg : IsPGroup p G)
    (hl : ∀ j, i ≤ j → j < M → Line p e j)
    (hs : ∀ j, i ≤ j → e (j+1) = ⁅e j,x⁆)
    (h : ⁅z,x⁆ ∈ gamma G M) (he : ⁅e i,z⁆ ∈ gamma G M) :
    ∀ y ∈ gamma G i, ⁅y,z⁆ ∈ gamma G M := by
  let f := QuotientGroup.mk' (gamma G M)
  let H := (Subgroup.centralizer ({f z} : Set (G ⧸ gamma G M))).comap f
  have iffH (y : G) : y ∈ H ↔ ⁅z,y⁆ ∈ gamma G M := by
    change f y ∈ Subgroup.centralizer ({f z} : Set (G ⧸ gamma G M)) ↔ _
    simp only [Subgroup.mem_centralizer_iff_commutator_eq_one, Set.mem_singleton_iff,
      forall_eq, ← map_commutatorElement]
    exact QuotientGroup.eq_one_iff _
  have hm : gamma G M ≤ H := by
    intro y hy
    change f y ∈ Subgroup.centralizer ({f z} : Set (G ⧸ gamma G M))
    rw [show f y = 1 from (QuotientGroup.eq_one_iff y).mpr hy]
    exact Subgroup.one_mem _
  have hei : e i ∈ H := (iffH _).mpr (by
    rw [← commutatorElement_inv]
    exact (gamma G M).inv_mem he)
  intro y hy
  rw [← commutatorElement_inv]
  exact (gamma G M).inv_mem ((iffH _).mp (chain_le hp hg hl hs H hm ((iffH _).mpr h) hei hy))

end Kourovka1490.Gap

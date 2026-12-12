import Kourovka1489.PairLinear
import Kourovka1489.GradedInterval

/-! Finite-field choices for the variation argument. The kernel estimate
also applies to an incomplete interval of base-p digits. -/
namespace Kourovka1489.Pair
open Kourovka1489.Graded Finset
open scoped Classical
universe u

def budget (N C : ℕ) := Lengths.bound 7 N + 2 + C
def exceptions (Q : Type u) [Group Q] (p i j : ℕ) : Set Q :=
  (⋃ n ∈ Ico i j, transitionKernel Q n) ∪ {x : Q | p^3 < Nat.card (Subgroup.centralizer {x})}

variable {Q : Type u} [Group Q] [Finite Q] {p i g j N C : ℕ} [Fact p.Prime]

theorem gap_small (hQ : IsPGroup p Q) (hp : Odd p)
    (hc : Group.nilpotencyClass Q = j+1) (hj : j = i+g+1) (hg : 0 < g)
    (hsmall : g ≤ p^7) (hw : (wide Q p).card ≤ N)
    (hk : Nat.card (ConjClasses Q) ≤ C*p^3)
    (hthin : ∀ n, i < n → n < j → width Q p n = 1)
    (hd : 2 ≤ width Q p j) :
    Small p (budget N C) (exceptions Q p i j) := by
  let J := (Ico 1 g).image fun k => transitionKernel Q (j-1-k)
  have hsub : (Ico i j).image (transitionKernel Q) ⊆
      insert (transitionKernel Q i) (insert (transitionKernel Q (j-1)) J) := by
    intro T hT
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hT
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    by_cases h : n = i
    · rw [h]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    by_cases he : n = j-1
    · rw [he]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨j-1-n,mem_Ico.mpr ⟨by omega,by omega⟩,by
      rw [show j-1-(j-1-n) = n by omega]⟩
  let T := (Ico 1 g).filter (fun n => 2 ≤ width Q p n)
  have ht : T.card ≤ N := by
    refine (card_le_card ?_).trans hw
    intro n hn
    have h₁ := (mem_Ico.mp (mem_filter.mp hn).1).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hn).2⟩
  have hj' : J.card ≤ Lengths.bound 7 T.card :=
    card_transitionKernel_length Q hQ hp hsmall (by omega) (fun n hn h => hthin n (by omega) h) hd
  have hB : ((Ico i j).image (transitionKernel Q)).card ≤ Lengths.bound 7 N + 2 := by
    have h := (card_le_card hsub).trans (card_insert_le _ _)
    have h' := card_insert_le (transitionKernel Q (j-1)) J
    have hh : Lengths.bound 7 T.card ≤ Lengths.bound 7 N := by
      unfold Lengths.bound
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
    omega
  exact (kernels Fact.out hQ _ (fun n hn => by have := (mem_Ico.mp hn).2; omega) hB).union
    (centralizers Fact.out hQ hk)

theorem outside_kernel {x : Q} (hx : x ∉ exceptions Q p i j) {n : ℕ} (hn : i ≤ n) (hn' : n < j) :
    x ∉ transitionKernel Q n :=
  fun h => hx (.inl (Set.mem_iUnion₂.mpr ⟨n,mem_Ico.mpr ⟨hn,hn'⟩,h⟩))

theorem active {x : Q} (hx : x ∉ exceptions Q p i j) {n : ℕ} (hn : i ≤ n) (hn' : n < j)
    (he : Elementary Q p (n+1)) :
    ∃ v ∈ W Q p (n+1), ⁅v,gen Q p (first p x)⁆ ≠ 0 := by
  have h := outside_kernel hx hn hn'
  rw [transitionKernel_eq he,Set.mem_preimage,SetLike.mem_coe,Jacobi.mem_gradeKernel] at h
  push Not at h
  exact h

theorem outside_first {x : Q} (hx : x ∉ exceptions Q p i j) (hi : i < j)
    (he : Elementary Q p (i+1)) : first p x ≠ 0 := by
  obtain ⟨v,_,hv⟩ := active hx le_rfl hi he
  intro hz
  simp [hz] at hv
  exact hv (lie_zero v (M := ModLie Q p))

end Kourovka1489.Pair

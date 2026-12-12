import Kourovka1489.Avoidance
import Kourovka1489.GradedKernels
import Kourovka1489.Tracked

/-! # A common element avoiding all transition kernels in a long singleton window -/
namespace Kourovka1489
open Finset
open scoped Classical commutatorElement
universe u

def kernelBudget (N : ℕ) := 1 + ∑ r ∈ range 7, Digits.bound r N

variable {p m a b t N r B j : ℕ}

theorem window_estimate (hp : p.Prime) (hr : 1 ≤ r) (ha : b ≤ a)
    (hs : m ≤ t + (N+a)) (ht : 2*t < 3*p^(r+1)) (hlarge : 2*N+6*a+4+4*B < p) :
    p*Hall.count p m b + B*p^(r+2+1) < p*p^(r+2+1) := by
  have h := JZ.hall_upper hp.two_le m b
  have hn : 2*m ≤ 3*p^(r+1) + 2*(N+a) := by omega
  have h1 := Nat.mul_le_mul hn (Nat.sub_le (p^2) 1)
  have h2 := Nat.mul_le_mul_left (2*(N+a))
    (Nat.pow_le_pow_right hp.pos (show 2 ≤ r+2 by omega))
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha)
    (Nat.pow_le_pow_right hp.pos (show 3 ≤ r+2 by omega))
  have h4 : p ≤ p^(r+2) := le_self_pow₀ hp.one_lt.le (by omega)
  have h5 := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hp.pos (r+2))
  have he : p^(r+1)*p^2 = p^(r+2+1) := by rw [← pow_add]
  have he' : p*p^(r+2) = p^(r+2+1) := (pow_succ' p _).symm
  have hk : Hall.count p m b + B*p^(r+2) < p^(r+2+1) := by linarith
  have hh := Nat.mul_lt_mul_of_pos_left hk hp.pos
  rw [mul_add, mul_left_comm p B, he'] at hh
  exact hh

theorem digit_budget (hr : r ≤ 6) {C : ℕ} (h : C ≤ N) :
    Digits.bound r C + 1 ≤ kernelBudget N := by
  have hl : Digits.bound r C ≤ Digits.bound r N := by
    unfold Digits.bound
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  have hs : Digits.bound r N ≤ ∑ i ∈ range 7, Digits.bound i N :=
    single_le_sum (f:=fun i => Digits.bound i N) (fun _ _ => Nat.zero_le _) (mem_range.mpr (show r < 7 by omega))
  unfold kernelBudget
  omega

variable (Q : Type u) [Group Q] [Finite Q]

theorem window_element (hp : p.Prime) (hQ : IsPGroup p Q) (ho : Odd p)
    (hc : Group.nilpotencyClass Q = j+1) (hj : p^r ≤ j) (hr : r ≤ 6)
    (hlines : ∀ i, j-p^r ≤ i → i < j → width Q p i = 1)
    (hwide : 2 ≤ width Q p j) (hN : (wide Q p).card ≤ N)
    (hk : p*Nat.card (ConjClasses Q) + kernelBudget N*p^(r+2+1) < p*p^(r+2+1)) :
    ∃ x : Q, x ^ (p^r) ∈ Subgroup.center Q ∧
      ∀ i, j-p^r ≤ i → i < j → x ∉ Graded.transitionKernel Q i := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent Q := hQ.isNilpotent
  let I := Ico (j-p^r) j
  let J := (Ico 1 (p^r)).image fun k => Graded.transitionKernel Q (j-1-k)
  have hpos := pow_pos hp.pos r
  have hsub : I.image (Graded.transitionKernel Q) ⊆ insert (Graded.transitionKernel Q (j-1)) J := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    have ⟨hi',hi''⟩ := mem_Ico.mp hi
    by_cases he : i = j-1
    · rw [he]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      exact mem_image.mpr ⟨j-1-i,mem_Ico.mpr ⟨by omega,by omega⟩,by
        rw [show j-1-(j-1-i) = i by omega]⟩
  have hsmall : ((Ico 1 (p^r)).filter fun n => 2 ≤ width Q p n).card ≤ N := by
    apply le_trans _ hN
    apply card_le_card
    intro i hi
    have ⟨h₁,h₂⟩ := mem_filter.mp hi
    have ⟨_,h₃⟩ := mem_Ico.mp h₁
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h₂⟩
  have hB := (card_le_card hsub).trans (card_insert_le _ _)
  have hJ := Graded.card_transitionKernel Q hQ ho hj hlines hwide
  have hb := hB.trans ((Nat.add_le_add_right hJ 1).trans (digit_budget hr hsmall))
  obtain ⟨x,hx,hc'⟩ := avoid_kernels Q hp hQ I
    (fun i hi => by have := (mem_Ico.mp hi).2; omega) hb hk
  have hbot : gamma Q (j+1) = ⊥ := by rw [← hc]; exact Subgroup.lowerCentralSeries_nilpotencyClass
  have hz : gamma Q j ≤ Subgroup.center Q :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hbot
  have hcard := factor_card Q hp hQ j
  rw [hbot, Subgroup.card_bot,mul_one] at hcard
  have hl : gamma Q j ≤ Subgroup.centralizer ({x} : Set Q) := fun y hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp (hz hy) x).symm
  refine ⟨x,hz (Power.pow_mem_of_centralizer hp hQ (gamma Q j) x r hl (hc'.trans ?_)),
    fun i hi hi' => hx i (mem_Ico.mpr ⟨hi,hi'⟩)⟩
  rw [hcard, ← pow_add, Nat.pow_le_pow_iff_right hp.one_lt]
  omega

end Kourovka1489

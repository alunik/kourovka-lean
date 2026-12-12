import Kourovka1489.Window
import Kourovka1489.Positions
import Kourovka1489.LongPower

/-! # A long singleton window cannot end in a wide layer -/
namespace Kourovka1489
open scoped commutatorElement
universe u
variable (G : Type u) [Group G] [Finite G] {p a N : ℕ} {f : ℕ → ℕ}

theorem no_window (hp : p.Prime) (hG : IsPGroup p G) (ho : Odd p) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (hlarge : 2*N+6*a+4+4*kernelBudget N < p) :
    NoWindow G p N := by
  intro j r hj hd hN hr h6 hl hu lines
  have ht : j+1 ≤ Group.nilpotencyClass G := hj
  have hpos := pow_pos hp.pos r
  have ht' : p^r ≤ j := by omega
  let Q := «prefix» G (j+1)
  have hQ : IsPGroup p Q := hG.to_quotient _
  have hc : Group.nilpotencyClass Q = j+1 := prefix_class G hp hG ht
  have hw : (wide Q p).card ≤ N := by
    rw [show wide Q p = _ from prefix_wide G hp hG ht]
    exact hN
  have hf' : f (j+1) ≤ a := (profile_mono G hp hG hf ht).trans_eq hend
  have hm := tracked_level G hp hG hf hend ht
  have hk := window_estimate (m:=level G p (j+1)) hp hr hf' (by omega) hu hlarge
  rw [← hf (j+1)] at hk
  have hwide : 2 ≤ width Q p j := by
    rw [show width Q p j = width G p j from prefix_width G hp hG (Nat.lt_succ_self j)]
    exact hd
  have hlines (i : ℕ) (hi : j-p^r ≤ i) (hi' : i < j) : width Q p i = 1 :=
    (prefix_width G hp hG (show i < j+1 by omega)).trans (lines i hi hi')
  obtain ⟨x,hx,havoid⟩ := window_element Q hp hQ ho hc ht' h6 hlines hwide hw hk
  have hw' : ∀ s < p^r, width Q p (j+1-p^r-1+s) = 1 :=
    fun s hs => hlines _ (by omega) (by omega)
  obtain ⟨s,hs,hzero⟩ := LongPower.exists_zero_transition hp hQ ho hc hr hl hwide hw' x hx
  apply havoid (j+1-p^r-1+s) (by omega) (by omega)
  intro y hy
  rw [← commutatorElement_inv]
  exact Subgroup.inv_mem _ (hzero y hy)

theorem tracked_positions (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a)
    (hlarge : 2*N+6*a+4+4*kernelBudget N < p) (hpoly : 25*(6*a+8)^2 < p)
    {j : ℕ} (hj : j < Group.nilpotencyClass G) (hd : 2 ≤ width G p j)
    (hN : (wideBefore G p (j+1)).card ≤ N) :
    j+1 ≤ (2*3^N)*p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := hG.exists_card_eq
  obtain ⟨b,hb⟩ := hall_law p hp G m hm
  have he := profile_last G hp hm hf hb
  rw [← he, hend] at hb
  have hc : Group.nilpotencyClass G < p^7 := by
    have h₁ := order_bound hp hm hb
    have h₂ := coclass_sum G hp hm
    have h₃ := Nat.mul_lt_mul_of_pos_right hpoly (pow_pos hp.pos 6)
    rw [pow_succ' p 6]
    omega
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  exact position_bound G hp hG hc (no_window G hp hG ho hf hend hlarge) N le_rfl j hj hd hN

end Kourovka1489

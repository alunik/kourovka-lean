import Kourovka1489.NoWindow

/-! # A reduction to short quotients, with the order hypothesis discharged

The crucial quantifier order allows the prime threshold to depend on N and C
but the bound B for the number of free double steps only on the abundance.
-/
namespace Kourovka1489
universe u

def ShortDoubles : Prop :=
  ∀ a : ℕ, ∃ B : ℕ, ∀ N C : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    ∀ (Q : Type u) [Group Q] [Finite Q], IsPGroup p Q →
      (wide Q p).card ≤ N → Nat.card (ConjClasses Q) ≤ C*p^3 →
      ∀ f : ℕ → ℕ, Profile Q p f → f (Group.nilpotencyClass Q) ≤ a →
        ∀ b ≤ a, (doublesAt Q p f b).card ≤ B

theorem few_of_short (hd : ShortDoubles.{u}) : EventuallyFewWide.{u} := by
  intro a
  obtain ⟨B,hB⟩ := hd a
  let N := (a+1)*(B+1)+1
  let C := 2*3^N+1
  obtain ⟨p₀,h₀⟩ := hB N (C+a+1)
  let cut := p₀ + (2*N+6*a+4+4*kernelBudget N) + 25*(6*a+8)^2 + 1
  refine ⟨(a+1)*(B+1),cut,?_⟩
  intro p n e hp hlo he G _ _ hm hk
  by_contra! hbig
  obtain ⟨j,hj,hw,hN⟩ := select_initial G hbig
  change (wideBefore G p (j+1)).card = N at hN
  have hG := IsPGroup.of_card hm
  obtain ⟨f,hf⟩ := exists_profile G hp hG
  have hend := profile_last G hp hm hf (a:=a) (by rw [Hall.count_eq he,hk])
  have hcut : 2*N+6*a+4+4*kernelBudget N < p := by unfold cut at hlo; omega
  have hpoly : 25*(6*a+8)^2 < p := by unfold cut at hlo; omega
  have hpos := tracked_positions G hp hG hf hend hcut hpoly hj hw hN.le
  have ht : j+1 ≤ Group.nilpotencyClass G := hj
  have hlev := tracked_level G hp hG hf hend ht
  have hL : level G p (j+1) ≤ C*p := by
    unfold C
    rw [add_mul,one_mul]
    omega
  let Q := «prefix» G (j+1)
  have hQ : IsPGroup p Q := hG.to_quotient _
  have hwide : (wide Q p).card = N := by
    rw [show wide Q p = _ from prefix_wide G hp hG ht, hN]
  have hkQ : Nat.card (ConjClasses Q) ≤ (C+a+1)*p^3 := tracked_count G hp hG hf hend ht hL
  obtain ⟨g,hg⟩ := exists_profile Q hp hQ
  have hlast := profile_last Q hp (prefix_card G hp hG (j+1)) hg (hf (j+1))
  have ha : f (j+1) ≤ a := (profile_mono G hp hG hf ht).trans_eq hend
  have hsmall := h₀ p hp (by unfold cut at hlo; omega) Q hQ hwide.le hkQ g hg (hlast.le.trans ha)
  have hcount := wide_le_of_doubles Q hp hQ hg hlast
    (B:=B) (fun b hb => hsmall b (hb.trans ha))
  have hfinal := hcount.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ ha))
  change (wide Q p).card = (a+1)*(B+1)+1 at hwide
  exact (Nat.not_le.mpr (Nat.lt_succ_self _)) (hwide.ge.trans hfinal)

theorem uniform_of_short (h : ShortDoubles.{u}) : UniformCoclass.{u} :=
  uniform_of_order_and_wide polynomial_order (few_of_short h)

end Kourovka1489

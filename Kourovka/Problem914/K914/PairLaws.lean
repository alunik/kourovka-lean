import K914.PairRatio
import K914.Chart

/-! Group-theoretic consequences of the faithful pair chart. -/

set_option autoImplicit false
namespace K914
open scoped commutatorElement
universe u v

variable {G : Type u} [Group G] {A B : Subgroup G}

theorem PairChart.laws {R : Type v} [NonUnitalCommRing R] (P : PairChart A B R)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Commute a a')
    (hB : ∀ b ∈ B, ∀ b' ∈ B, Commute b b')
    (htA : ∀ a ∈ A, IsOfFinOrder a) (htB : ∀ b ∈ B, IsOfFinOrder b) :
    PairLaws A B where
  comm_pi ha hb hpa hpb :=
    P.pi_comm htA (u := ⟨_,ha⟩) (v := ⟨_,hb⟩) hpa hpb
  opposite ha hb hd := by
    apply commutatorElement_eq_one_iff_commute.mp
    apply (ha.2.2 _ hb.1).eq_one_of_disjoint _ hd
    rw [← commutatorElement_inv]
    exact (hb.2.2 _ ha.1).inv
  disp π {a b a' b'} ha hb ha' hb' hs :=
    P.disp_primary_ker htA π (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩) hs
  swap_iff ha hb ha' hb' hs :=
    P.swap_pi_iff htA (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩) hs
  swap_right_iff ha hb ha' hb' hs :=
    P.swap_right_pi_iff htB (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩) hs
  fixed_disp ha hb ha' hb' hs hpb hfix :=
    P.pi_fixed_disp htA (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩) hs hpb hfix
  comm_ratio ha hb ha' hb' hs hz hz' hw ht he :=
    P.comm_ratio (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩)
      (z := ⟨_,hz⟩) (z' := ⟨_,hz'⟩) (w := ⟨_,hw⟩) hs ht he
  ratio_pi ha hb ha' hb' hs hz hz' hw ht hpb hd :=
    P.ratio_pi htA hA (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩)
      (z := ⟨_,hz⟩) (z' := ⟨_,hz'⟩) (w := ⟨_,hw⟩) hs ht hpb hd
  twist ha hb ha' hb' hs hz hz' hw ht hd he hpe :=
    P.twist htA hB (u := ⟨_,ha⟩) (v := ⟨_,hb⟩)
      (u' := ⟨_,ha'⟩) (v' := ⟨_,hb'⟩)
      (z := ⟨_,hz⟩) (z' := ⟨_,hz'⟩) (w := ⟨_,hw⟩) (e := ⟨_,he⟩) hs ht hd hpe
  comm_congr ha hz hb hpb hd :=
    P.pi_comm_congr htA (u := ⟨_,ha⟩) (v := ⟨_,hb⟩) (u' := ⟨_,hz⟩) hpb hd
  ker_mul ha hz :=
    ⟨A.mul_mem ha.1 hz.1, ha.2.1.mul hz.2.1 (hA _ ha.1 _ hz.1), fun b hb =>
      P.pi_comm_mul htA (u := ⟨_,ha.1⟩) (u' := ⟨_,hz.1⟩) (v := ⟨b,hb⟩)
        (ha.2.2 b hb) (hz.2.2 b hb)⟩
  ker_inv ha :=
    ⟨A.inv_mem ha.1, ha.2.1.inv, fun b hb =>
      P.pi_comm_inv htA (u := ⟨_,ha.1⟩) (v := ⟨b,hb⟩) (ha.2.2 b hb)⟩

theorem pair_laws
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Commute a a')
    (hB : ∀ b ∈ B, ∀ b' ∈ B, Commute b b')
    (hAB : ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a*b)
    (hcA : ∀ a ∈ A, (∀ b ∈ B, b*a*b⁻¹ ∈ A) → a = 1)
    (hcB : ∀ b ∈ B, (∀ a ∈ A, a*b*a⁻¹ ∈ B) → b = 1)
    (htA : ∀ a ∈ A, IsOfFinOrder a) (htB : ∀ b ∈ B, IsOfFinOrder b) :
    PairLaws A B := by
  obtain ⟨R, _, ⟨P⟩⟩ := pair_chart hA hB hAB hcA hcB
  exact P.laws hA hB htA htB

end K914

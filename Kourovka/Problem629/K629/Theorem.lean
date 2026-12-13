import K629.Dilation
import K629.Compact
import K629.AbEx
import K629.ClassTwo
import K629.Linear
import K629.Transfer
import K629.Adjust
import K629.Kill

set_option autoImplicit false
noncomputable section
namespace K629
universe u
variable {H : Type u} [Group H]

private theorem translation_lifts (f : MulAut H ≃* A) :
    ∀ v, ∃ x, piH f x = tr v :=
  range_tr f (noncomm f) (fun _ _ hx hy => B_trans hx hy)

private theorem choose_lift (f : MulAut H ≃* A) : Nonempty (ChoiceLift f) := by
  have sur := translation_lifts f
  by_cases h : ∀ x, (piH f x).b = 1
  · obtain ⟨lifts,fix⟩ := class_two f h sur (fun _ _ hx hy => B_trans hx hy)
    choose x px x7 using lifts
    refine ⟨{ x := x, px := px, good := fun a => a ^ 7 = 1, one := one_pow 7,
              mul := ?_, inv := ?_, conj := ?_, pick := x7, fix := fix }⟩
    · intro a b ha hb
      rw [ClassTwo.pow7 f h, ha, hb, one_mul]
    · intro a ha
      rw [inv_pow,ha,inv_one]
    · intro d a ha
      change (MulAut.conj d a)^7 = 1
      rw [← map_pow,ha,map_one]
  · obtain ⟨t,ht⟩ := neg_present f sur B_neg h
    choose x px using sur
    refine ⟨{ x := x, px := px, good := fun _ => True, one := trivial,
              mul := fun {_ _} _ _ => trivial, inv := fun {_} _ => trivial,
              conj := fun _ {_} _ => trivial, pick := fun _ => trivial, fix := ?_ }⟩
    intro z hz _
    have he : f.symm (linA negB) = MulAut.conj t := by
      rw [← ht]
      exact f.symm_apply_apply _
    rw [he]
    change t * z * t⁻¹ = z
    rw [← (central_of_pi hz t).eq, mul_inv_cancel_right]

/-- Every abstract group, without a cardinality bound, is excluded. -/
theorem no_abstract (f : MulAut H ≃* A) : False := by
  obtain ⟨s⟩ := choose_lift f
  let c := s.k e1 e2
  have hc : piH f c = 1 := s.pk e1 e2
  have h7 : c ^ 7 = 1 := s.kseven e1 e2
  by_cases he : c = 1
  · apply s.impossible4 1 (fun _ => rfl)
    have h1 : s.deltaK e1 e2 = 1 := Subtype.ext he
    rw [h1,one_pow,map_one]
  have hk : ∀ ξ : compD (piH f) →* Multiplicative F,
      (∀ d, piH f d.val = 1 → ξ d = 1) → ∀ d, ξ d = 1 := by
    by_cases h : ∀ x, (piH f x).b = 1
    · exact fun _ hξ d => hξ d (A.ext d.property (h d.val))
    · have hs := neg_present f (translation_lifts f) B_neg h
      exact kill_char f (translation_lifts f) hs c hc he h7
  obtain ⟨T,m,hm,hT⟩ := transfer_center H (piH f) (pker f) B_card hk
  obtain ⟨δ,hδ,hc'⟩ := adjust (piH f) (pker f) c hc h7 T m hm hT
  rcases hc' with hc' | ⟨hc',hmv⟩
  · exact s.impossible4 δ hδ (Subtype.ext hc')
  · exact s.impossible1 δ hδ (Subtype.ext hc') hmv

theorem A_finite : Finite A := by
  let : Finite B := B_finite
  exact Finite.of_injective (fun a : A => (a.v, a.b))
    (fun _ _ h => A.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Mel'nikov's problem 6.29. The witness can be taken compact Hausdorff.
The quantified discrete groups may live in any universe. -/
theorem kourovka_6_29 :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K)
      (_ : IsTopologicalGroup K) (_ : CompactSpace K) (_ : T2Space K),
      Finite (K ≃ₜ* K) ∧
        ∀ (H : Type u) [Group H], ¬ Nonempty (MulAut H ≃* (K ≃ₜ* K)) := by
  obtain ⟨K,g,t,gt,cp,sep,⟨e⟩⟩ := compact_model
  let : Finite A := A_finite
  refine ⟨K,g,t,gt,cp,sep,Finite.of_injective e e.injective,?_⟩
  rintro H _ ⟨i⟩
  exact no_abstract (i.trans e)

end K629

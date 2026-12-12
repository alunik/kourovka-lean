import K55.SlopeProjection

/-!
The simultaneous slope list for a finite-dimensional pair over a complete nonarchimedean
field. Each entry has an equivariant image, hence supplies a nonzero seminorm on the
original space. The determinant identities count entries with their dimensions.
-/

noncomputable section
set_option autoImplicit false
namespace K55

open Module
universe u v

def ScaleValue (K : Type*) [NormedField K] (r : ℝ) : Prop :=
  0 < r ∧ ∃ (d : ℕ) (a : K), 0 < d ∧ r^d = ‖a‖

structure SlopeList {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (P Q : SlopeOp K V) (q : K) (l : List (ℝ × ℝ)) : Prop where
  length : l.length = finrank K V
  prod_fst : (l.map Prod.fst).prod = P.detNorm
  prod_snd : (l.map Prod.snd).prod = Q.detNorm
  value : ∀ t ∈ l, ScaleValue K t.1 ∧ ScaleValue K t.2
  image : ∀ t ∈ l, SlopeImage P Q q t
  pure : ∀ t, (∀ u ∈ l, u = t) → Scaled P Q t

section
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]

lemma simple_slope_list (P Q : SlopeOp K V)
    {q : K} (hq : ‖q‖ = 1) (hc : ∀ x, P (Q x) = q • Q (P x)) (hs : SlopeSimple P Q) :
    ∃ t : ℝ × ℝ, ScaleValue K t.1 ∧ ScaleValue K t.2 ∧ Scaled P Q t ∧
      SlopeList P Q q (List.replicate (finrank K V) t) := by
  obtain ⟨p,r,s,hr,hs',hp,hq',hpr,hps⟩ := exists_adapted_gauge P Q hq hc hs
  let t : ℝ × ℝ := (r,s)
  have ht : Scaled P Q t := ⟨p,hp,hq'⟩
  have hv : ScaleValue K t.1 ∧ ScaleValue K t.2 := ⟨⟨hr,hpr⟩,⟨hs',hps⟩⟩
  have hm : t ∈ List.replicate (finrank K V) t := List.mem_replicate.mpr ⟨finrank_pos.ne',rfl⟩
  refine ⟨t,hv.1,hv.2,ht, List.length_replicate,?_,?_,?_,?_,?_⟩
  · rw [List.map_replicate,List.prod_replicate,P.detNorm_scale p hr hp]
  · rw [List.map_replicate,List.prod_replicate,Q.detNorm_scale p hs' hq']
  · intro u hu
    rwa [List.eq_of_mem_replicate hu]
  · intro u hu
    rw [List.eq_of_mem_replicate hu]
    exact ht.image hc
  · intro u hu
    rwa [← hu t hm]

omit [IsUltrametricDist K] [Nontrivial V] in
lemma SlopeList.extend {E F : Type u}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] [Nontrivial F]
    {P Q : SlopeOp K V} {B D : SlopeBlock K E F} {e : (E × F) ≃ₗ[K] V}
    (hB : B.Models P e) (hD : D.Models Q e)
    {q : K} (hc : B.CommutesUpTo D q) {l : List (ℝ × ℝ)} {t : ℝ × ℝ}
    (hL : SlopeList B.left D.left q l)
    (ht₁ : ScaleValue K t.1) (ht₂ : ScaleValue K t.2) (ht : Scaled B.right D.right t)
    (hR : SlopeList B.right D.right q (List.replicate (finrank K F) t)) :
    SlopeList P Q q (l ++ List.replicate (finrank K F) t) := by
  have hm : t ∈ List.replicate (finrank K F) t := List.mem_replicate.mpr ⟨finrank_pos.ne',rfl⟩
  constructor
  · rw [List.length_append,hL.length,hR.length,← e.finrank_eq,finrank_prod]
  · rw [List.map_append,List.prod_append,hL.prod_fst,hR.prod_fst,hB.det]
  · rw [List.map_append,List.prod_append,hL.prod_snd,hR.prod_snd,hD.det]
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact hL.value u h
    · exact hR.value u h
  · intro u hu
    by_cases he : u = t
    · rw [he]
      exact hB.quotient hD hc ht
    have h : u ∈ l := (List.mem_append.mp hu).resolve_right
      (fun h ↦ he (List.eq_of_mem_replicate h))
    obtain ⟨h1,h2⟩ := hL.value u h
    exact hB.lift hD hc (hL.image u h) ht h1.1 h2.1 ht₁.1 ht₂.1 he
  · intro u hu
    have he := hu t (List.mem_append.mpr (Or.inr hm))
    subst u
    exact hB.equal_scales hD ht₁.1 ht₂.1
      (hL.pure t fun w hw ↦ hu w (List.mem_append.mpr (Or.inl hw))) ht

theorem exists_slope_list (P Q : SlopeOp K V)
    {q : K} (hq : ‖q‖ = 1) (hc : ∀ x, P (Q x) = q • Q (P x)) :
    ∃ l : List (ℝ × ℝ), SlopeList P Q q l := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : FiniteDimensional K W) (_ : Nontrivial W) (R S : SlopeOp K W),
      finrank K W ≤ n → (∀ x, R (S x) = q • S (R x)) → ∃ l, SlopeList R S q l from
    aux (finrank K V) V inferInstance inferInstance inferInstance inferInstance P Q le_rfl hc
  intro n
  induction n with
  | zero =>
    intro W g m fd nt R S hd _
    exact False.elim ((show 0 < finrank K W from finrank_pos).not_ge hd)
  | succ n ih =>
    intro W g m fd nt R S hd h
    by_cases hs : SlopeSimple R S
    · obtain ⟨t,_,_,_,hl⟩ := simple_slope_list R S hq h hs
      exact ⟨_,hl⟩
    unfold SlopeSimple at hs
    push Not at hs
    obtain ⟨U,hU,hU',hU0,hUt⟩ := hs
    obtain ⟨A,hUA,hA⟩ := exists_maximal_ge_of_wellFoundedGT (SlopeStableProper R S)
      U ⟨hUt,hU,hU'⟩
    obtain ⟨B,hAB⟩ := A.exists_isCompl
    have ha : A ≠ ⊤ := hA.1.1
    have ha' : A ≠ ⊥ := fun he ↦ hU0 (bot_unique (he ▸ hUA))
    have hb : B ≠ ⊥ := by
      intro he
      have e := hAB.sup_eq_top
      rw [he,sup_bot_eq] at e
      exact ha e
    have na : Nontrivial A := Submodule.nontrivial_iff_ne_bot.mpr ha'
    have nb : Nontrivial B := Submodule.nontrivial_iff_ne_bot.mpr hb
    obtain ⟨C,hC⟩ := R.exists_block A B hAB hA.1.2.1
    obtain ⟨D,hD⟩ := S.exists_block A B hAB hA.1.2.2
    have hcd := hC.comm hD h
    have hdim := Submodule.finrank_lt ha
    obtain ⟨l,hl⟩ := ih A inferInstance inferInstance inferInstance na C.left D.left (by omega) hcd.left
    obtain ⟨t,ht₁,ht₂,ht,hr⟩ := simple_slope_list C.right D.right hq hcd.1
      (hC.simple hD hA)
    exact ⟨_,SlopeList.extend hC hD hcd hl ht₁ ht₂ ht hr⟩

end
end K55

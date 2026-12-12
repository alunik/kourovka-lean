import Rychkov.Expansions
import Rychkov.Divisible
import Rychkov.Cards

set_option autoImplicit false
noncomputable section

namespace Rychkov

universe u v
variable {I A D : Type u} [AddCommGroup A] [AddCommGroup D]

/-- Restriction of a surjection satisfies the two independent solvability tests. -/
theorem restriction_test (f : (I → ℤ) →+ A) (hf : Function.Surjective f) :
    Test (f.comp (bounded I).subtype) := by
  constructor
  · intro w hw
    obtain ⟨t, ht⟩ := evaluate w hw
    refine ⟨f ∘ t, ?_⟩
    intro n
    change f (t n) = f (w n) + (n+2) • f (t (n+1))
    rw [ht n, map_add, map_nsmul]
  · intro a
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨w,hw,t,ht,h0⟩ := expand x
    refine ⟨w, hw, f ∘ t, ?_, by simp [h0]⟩
    intro n
    change f (t n) = f (w n) + (n+2) • f (t (n+1))
    rw [ht n, map_add, map_nsmul]

/-- Split off the full kernel of the head-term map. -/
theorem split_eta (A : Type u) [AddCommGroup A] :
    Nonempty (A ≃+ ((eta A).ker × (eta A).range)) := by
  let K := (eta A).ker
  obtain ⟨r,hr⟩ := extend_hom (ker_root A) K (AddMonoidHom.id K)
  have fixed (k : K) : r k = k := hr k
  let g := r.prod (eta A).rangeRestrict
  refine ⟨AddEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro a b h
    have h₁ : r a = r b := congrArg Prod.fst h
    have h₂ : eta A a = eta A b := congrArg (fun z => z.2.val) h
    have hk : a - b ∈ K := by
      change eta A (a - b) = 0
      rw [map_sub, h₂, sub_self]
    have eq : r (a - b) = (⟨a - b, hk⟩ : K) := fixed ⟨a - b, hk⟩
    rw [map_sub, h₁, sub_self] at eq
    exact sub_eq_zero.mp (congrArg Subtype.val eq.symm)
  · rintro ⟨d, ⟨_, ⟨x, rfl⟩⟩⟩
    refine ⟨(x - (r x : A)) + (d : A), Prod.ext ?_ (Subtype.ext ?_)⟩
    · change r (x - (r x : A) + (d : A)) = d
      rw [map_add, map_sub, fixed, fixed, sub_self, zero_add]
    · change eta A (x - (r x : A) + (d : A)) = eta A x
      rw [map_add, map_sub, show eta A (r x) = 0 from (r x).property,
        show eta A d = 0 from d.property, sub_zero, add_zero]

/-- Arbitrary parameters give an image. The abelian group L carrying
the additive data can even live in a larger universe. -/
theorem constructed_image {L : Type v} [AddCommGroup L] [Infinite I]
    (m : bounded I →+ L) (hd : RootClosed D) (hsize : Nonempty (D ↪ Set I)) :
    ∃ f : (I → ℤ) →+ (D × series m), Function.Surjective f := by
  obtain ⟨d, hd'⟩ := divisible_image hd hsize
  obtain ⟨g, hg⟩ := series_image m
  obtain ⟨e⟩ := two_copies I
  let cut (p : I → I) : (I → ℤ) →+ (I → ℤ) := {
    toFun x := x ∘ p
    map_zero' := rfl
    map_add' := by intros; rfl }
  refine ⟨(d.comp (cut (e ∘ Sum.inl))).prod (g.comp (cut (e ∘ Sum.inr))), ?_⟩
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := hd' a
  obtain ⟨y,rfl⟩ := hg b
  let z := Sum.elim x y ∘ e.symm
  have hl : cut (e ∘ Sum.inl) z = x := by
    funext i
    change Sum.elim x y (e.symm (e (Sum.inl i))) = x i
    rw [e.symm_apply_apply]; rfl
  have hr : cut (e ∘ Sum.inr) z = y := by
    funext i
    change Sum.elim x y (e.symm (e (Sum.inr i))) = y i
    rw [e.symm_apply_apply]; rfl
  exact ⟨z, Prod.ext (congrArg d hl) (congrArg g hr)⟩

theorem recover (m : bounded I →+ A) (hm : Test m) :
    Nonempty (A ≃+ ((eta A).ker × series m)) := by
  rw [(test_iff_series m).mp hm]
  exact split_eta A

/-- Rychkov, Kourovka Notebook 11.89. A criterion on the proposed target
using finite-range functions and separate countable systems of equations. -/
theorem kourovka_11_89 (I A : Type u) [Infinite I] [AddCommGroup A] :
    (∃ f : (I → ℤ) →+ A, Function.Surjective f) ↔
      Nonempty (A ↪ Set I) ∧ ∃ m : bounded I →+ A, Test m := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨size_of_image f hf, _, restriction_test f hf⟩
  · rintro ⟨⟨e⟩,m,hm⟩
    obtain ⟨i⟩ := recover m hm
    have hsize : Nonempty ((eta A).ker ↪ Set I) :=
      ⟨(Function.Embedding.subtype _).trans e⟩
    obtain ⟨f,hf⟩ := constructed_image m (ker_root A) hsize
    exact ⟨i.symm.toAddMonoidHom.comp f, i.symm.surjective.comp hf⟩

end Rychkov

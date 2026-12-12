import K1939.SuperSections

set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1939
variable {G J : Type} [Group G] [Group J]

namespace SuperAux

/-- Take the inverse image of an elementary abelian subgroup inside R. Its
section by the restricted kernel carries the given local action. -/
private theorem image_line [Finite J] (f : G →* J) (hf : Function.Surjective f)
    (R : Subgroup G) [nr : R.Normal]
    (h : ∀ A D : Subgroup G, Slice ⊤ A D → A ≤ R → (∀ x ∈ R, Fixes A D x) →
      Quiet ⊤ A D ∧ (∀ x : G, Fixes A D (x ^ 4)))
    (V : Subgroup J) [V.Normal] (hne : V ≠ ⊥) (hvp : V ≤ R.map f)
    (hvc : V ≤ centralizer (R.map f : Set J)) (hve : ∀ v ∈ V, v ^ 5 = 1) :
    ∃ v ∈ V, v ≠ (1 : J) ∧ (zpowers v).Normal := by
  let A := R ⊓ V.comap f
  let D := R ⊓ f.ker
  have hra : A ≤ R := inf_le_left
  have hrfix : ∀ x ∈ R, Fixes A D x := by
    intro x hx u hu
    refine ⟨R.mul_mem (nr.conj_mem _ hu.1 x) (R.inv_mem hu.1), ?_⟩
    change f ⁅x, u⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_centralizer_iff.mp (hvc hu.2) _ ⟨x, hx, rfl⟩
  have hs : Slice ⊤ A D := by
    refine ⟨?_, le_top, le_normalizer_of_normal, le_normalizer_of_normal,
      fun x hx => hrfix x (hra hx), ?_⟩
    · intro u hu
      refine ⟨hu.1, ?_⟩
      change f u ∈ V
      rw [show f u = 1 from hu.2]
      exact V.one_mem
    · intro u hu
      refine ⟨R.pow_mem hu.1 5, ?_⟩
      change f (u ^ 5) = 1
      rw [map_pow, hve _ hu.2]
  obtain ⟨hq, h4⟩ := h A D hs hra hrfix
  have hact (x : G) (hx : Fixes A D x) : ∀ v ∈ V, MulAut.conj (f x) v = v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hvp hv
    have he : f ⁅x, u⁆ = 1 := (hx u ⟨hu, hv⟩).2
    rw [map_commutatorElement, commutatorElement_def, mul_inv_eq_one] at he
    exact he
  apply eigen_line V _ hve _ _ hne
  · intro u hu v hv
    exact mem_centralizer_iff.mp (hvc hv) u (hvp hu)
  · intro x
    obtain ⟨g, rfl⟩ := hf x
    rw [← map_pow]
    exact hact _ (h4 g)
  · intro x y
    obtain ⟨g, rfl⟩ := hf x
    obtain ⟨k, rfl⟩ := hf y
    rw [← map_commutatorElement]
    exact hact _ (hq g (mem_top _) k (mem_top _))

private theorem image_two (f : G →* J) (hf : Function.Surjective f)
    (R : Subgroup G) [R.Normal] [(R.map f).Normal]
    (hq : IsPGroup 2 (G ⧸ R)) : IsPGroup 2 (J ⧸ R.map f) := by
  intro z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.map f) z
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨k, hk⟩ := hq (QuotientGroup.mk' R x)
  rw [← map_pow] at hk
  refine ⟨k, ?_⟩
  rw [← map_pow, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_, (QuotientGroup.eq_one_iff _).mp hk, rfl⟩

/-- Every nontrivial normal subgroup of a quotient contains a normal line of
prime order. The line lies in the image of R unless the intersection is trivial. -/
private theorem prime_line [Finite J] (f : G →* J) (hf : Function.Surjective f)
    (R : Subgroup G) [nr : R.Normal] (hp : IsPGroup 5 R) (hq : IsPGroup 2 (G ⧸ R))
    (h : ∀ A D : Subgroup G, Slice ⊤ A D → A ≤ R → (∀ x ∈ R, Fixes A D x) →
      Quiet ⊤ A D ∧ (∀ x : G, Fixes A D (x ^ 4)))
    (B : Subgroup J) [B.Normal] (hb : B ≠ ⊥) :
    ∃ U : Subgroup J, U.Normal ∧ U ≤ B ∧ (Nat.card U).Prime := by
  have np := nr.map f hf
  by_cases hd : B ⊓ R.map f = ⊥
  · obtain ⟨v, hv, hvz, hv2, hvn⟩ := two_piece _ B (image_two f hf R hq) hb hd
    refine ⟨zpowers v, normal_of_le_center (zpowers_le.mpr hvz), zpowers_le.mpr hv, ?_⟩
    rw [Nat.card_zpowers, orderOf_eq_prime hv2 hvn]
    exact Nat.prime_two
  · obtain ⟨V, nv, hne, hvb, hvp, hvc, hve⟩ := five_piece _ B (hp.map f) hd
    obtain ⟨v, hv, hvn, n⟩ := image_line f hf R h V hne hvp hvc hve
    refine ⟨zpowers v, n, zpowers_le.mpr (hvb hv), ?_⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [Nat.card_zpowers, orderOf_eq_prime (hve v hv) hvn]
    exact Fact.out

end SuperAux

/-- Normal 5-by-2 groups whose indicated abelian sections have commuting
conjugations of exponent dividing four are supersoluble. -/
theorem super_of_local [Finite G] (R : Subgroup G) (hr : R.Normal)
    (hp : IsPGroup 5 R) (hq : IsPGroup 2 (G ⧸ R))
    (h : ∀ A D : Subgroup G, Slice ⊤ A D → A ≤ R → (∀ x ∈ R, Fixes A D x) →
      Quiet ⊤ A D ∧ (∀ x : G, Fixes A D (x ^ 4))) : Super G := by
  intro D A nd na hda
  let f := QuotientGroup.mk' D
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective D
  have hk : f.ker = D := QuotientGroup.ker_mk' D
  have nb := na.map f hf
  have hb : A.map f ≠ ⊥ := fun e => hda.not_ge ((A.map_eq_bot_iff.mp e).trans hk.le)
  obtain ⟨U, nu, hua, hu⟩ := SuperAux.prime_line f hf R hp hq h (A.map f) hb
  refine ⟨U.comap f, inferInstance, ?_, ?_, ?_⟩
  · have hnu : U ≠ ⊥ := U.one_lt_card_iff_ne_bot.mp hu.one_lt
    have ht := (comap_lt_comap_of_surjective (f := f) hf).mpr (bot_lt_iff_ne_bot.mpr hnu)
    rw [MonoidHom.comap_bot, hk] at ht
    exact ht
  · exact (comap_mono hua).trans (comap_map_eq_self (f := f) (hk.le.trans hda.le)).le
  · have hi := relIndex_ker (U.comap f) f
    rw [hk, map_comap_eq_self_of_surjective hf] at hi
    exact hi.symm ▸ hu

end K1939

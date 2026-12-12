import K1252.Basic

/-!
Right orders on free groups from Nielsen–Schreier and Zorn's lemma.

A cone here is the positive part of a right-invariant total preorder.
At a nontrivial tied subgroup, an integer-valued homomorphism refines the
preorder while preserving all earlier strict comparisons.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Holland

variable {G : Type} [Group G]

structure Cone (P : Set G) : Prop where
  one : (1 : G) ∉ P
  pos : ∀ {a b : G}, a ∈ P → b ∈ P → a * b ∈ P
  neg : ∀ {a b : G}, a ∉ P → b ∉ P → a * b ∉ P

theorem maximal_cone (G : Type) [Group G] :
    ∃ P : Set G, Cone P ∧ ∀ Q : Set G, Cone Q → P ⊆ Q → Q ⊆ P := by
  have ub : ∀ c ⊆ {P : Set G | Cone P}, IsChain (· ⊆ ·) c →
      ∃ u ∈ {P : Set G | Cone P}, ∀ v ∈ c, v ⊆ u := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun v hv _ hx => Set.mem_sUnion.mpr ⟨v, hv, hx⟩⟩
    constructor
    · intro hone
      obtain ⟨Q, hQ, hmem⟩ := Set.mem_sUnion.mp hone
      exact (show Cone Q from hc hQ).one hmem
    · intro a b ha hb
      obtain ⟨P, hP, hp⟩ := Set.mem_sUnion.mp ha
      obtain ⟨Q, hQ, hq⟩ := Set.mem_sUnion.mp hb
      rcases hchain.total hP hQ with h | h
      · exact Set.mem_sUnion.mpr ⟨Q, hQ, (show Cone Q from hc hQ).pos (h hp) hq⟩
      · exact Set.mem_sUnion.mpr ⟨P, hP, (show Cone P from hc hP).pos hp (h hq)⟩
    · intro a b ha hb hmul
      obtain ⟨Q, hQ, hmem⟩ := Set.mem_sUnion.mp hmul
      have hs : Q ⊆ ⋃₀ c := fun _ hx => Set.mem_sUnion.mpr ⟨Q, hQ, hx⟩
      exact (show Cone Q from hc hQ).neg (fun h => ha (hs h)) (fun h => hb (hs h)) hmem
  obtain ⟨P, hP⟩ := zorn_subset _ ub
  exact ⟨P, hP.prop, fun Q hQ hsub => hP.2 hQ hsub⟩

variable {P : Set G}

/-- The elements tied with the identity form a subgroup. -/
def tied (hp : Cone P) : Subgroup G where
  carrier := {x | x ∉ P ∧ x⁻¹ ∉ P}
  one_mem' := ⟨hp.one, by simpa using hp.one⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨hp.neg hx.1 hy.1, by rw [mul_inv_rev]; exact hp.neg hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

def refineCone (hp : Cone P) (f : tied hp →* Multiplicative ℤ) : Set G :=
  {x | x ∈ P ∨ ∃ hx : x ∈ tied hp, 1 < f ⟨x, hx⟩}

theorem refineCone_cone (hp : Cone P) (f : tied hp →* Multiplicative ℤ) :
    Cone (refineCone hp f) := by
  constructor
  · rintro (h | ⟨h, hlt⟩)
    · exact hp.one h
    · change 1 < f 1 at hlt
      exact (lt_irrefl (1 : Multiplicative ℤ)) ((map_one f) ▸ hlt)
  · intro a b ha hb
    rcases ha with ha | ⟨ha, hfa⟩ <;> rcases hb with hb | ⟨hb, hfb⟩
    · exact Or.inl (hp.pos ha hb)
    · left
      by_contra h
      exact hp.neg h hb.2 (by simpa using ha)
    · left
      by_contra h
      exact hp.neg ha.2 h (by simpa using hb)
    · right
      refine ⟨(tied hp).mul_mem ha hb, ?_⟩
      change 1 < f (⟨a, ha⟩ * ⟨b, hb⟩)
      rw [map_mul]
      exact one_lt_mul' hfa hfb
  · intro a b ha hb hmul
    have ha' : a ∉ P := fun hx => ha (Or.inl hx)
    have hb' : b ∉ P := fun hx => hb (Or.inl hx)
    rcases hmul with hmul | ⟨hm, hgt⟩
    · exact hp.neg ha' hb' hmul
    have hat : a ∈ tied hp :=
      ⟨ha', fun h => hp.neg hb' hm.2 (by simpa [mul_inv_rev] using h)⟩
    have hbt : b ∈ tied hp :=
      ⟨hb', fun h => hp.neg hm.2 ha' (by simpa [mul_inv_rev, mul_assoc] using h)⟩
    have hfa : f ⟨a, hat⟩ ≤ 1 := le_of_not_gt fun h => ha (Or.inr ⟨hat, h⟩)
    have hfb : f ⟨b, hbt⟩ ≤ 1 := le_of_not_gt fun h => hb (Or.inr ⟨hbt, h⟩)
    change 1 < f (⟨a, hat⟩ * ⟨b, hbt⟩) at hgt
    rw [map_mul] at hgt
    exact hgt.not_ge (mul_le_one' hfa hfb)

theorem full_cone (G : Type) [Group G] [IsFreeGroup G] :
    ∃ P : Set G, Cone P ∧ ∀ a : G, a ∉ P → a⁻¹ ∉ P → a = 1 := by
  obtain ⟨P, hp, hmax⟩ := maximal_cone G
  let H := tied hp
  let f : H →* Multiplicative ℤ :=
    IsFreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
  have hsub := hmax _ (refineCone_cone hp f) (fun _ h => Or.inl h)
  have hempty (i : IsFreeGroup.Generators H) : False := by
    let a : H := IsFreeGroup.of i
    have hpos : 1 < f a := by
      dsimp only [a, f]
      rw [IsFreeGroup.lift_of]
      exact (show (0 : ℤ) < 1 by decide)
    exact a.property.1 (hsub (Or.inr ⟨a.property, hpos⟩))
  have hEq : MonoidHom.id H = 1 := IsFreeGroup.ext_hom (fun i => (hempty i).elim)
  refine ⟨P, hp, ?_⟩
  intro x hx hx'
  have he : (⟨x, hx, hx'⟩ : H) = 1 := DFunLike.congr_fun hEq ⟨x, hx, hx'⟩
  exact congrArg Subtype.val he

@[instance_reducible] def rightLinear (hp : Cone P) (ht : ∀ a : G, a ∉ P → a⁻¹ ∉ P → a = 1) :
    LinearOrder G where
  le a b := a * b⁻¹ ∉ P
  le_refl a := by simpa using hp.one
  le_trans a b c hab hbc := by
    change a * b⁻¹ ∉ P at hab
    change b * c⁻¹ ∉ P at hbc
    simpa [mul_assoc] using hp.neg hab hbc
  le_antisymm a b hab hba := by
    change b * a⁻¹ ∉ P at hba
    exact mul_inv_eq_one.mp (ht (a * b⁻¹) hab (by simpa [mul_inv_rev] using hba))
  le_total a b := by
    by_cases h : a * b⁻¹ ∈ P
    · right
      intro h'
      exact hp.one (by simpa [mul_assoc] using hp.pos h (show b * a⁻¹ ∈ P from h'))
    · exact Or.inl h
  toDecidableLE := Classical.decRel _

theorem free_right_order (G : Type) [Group G] [IsFreeGroup G] :
    ∃ _ : LinearOrder G, MulRightMono G := by
  obtain ⟨P, hp, ht⟩ := full_cone G
  refine ⟨rightLinear hp ht, ⟨?_⟩⟩
  intro a b c h
  change b * c⁻¹ ∉ P at h
  change b * a * (c * a)⁻¹ ∉ P
  simpa [mul_inv_rev, mul_assoc] using h

end K1252.Holland

#print axioms K1252.Holland.free_right_order

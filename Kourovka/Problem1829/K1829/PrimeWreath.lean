import K1829.Common

set_option autoImplicit false
namespace K1829.PrimeAux
open Subgroup
variable {F : GClass} {G : Type} [Group G] {p : ℕ}

/-- Restriction to a subgroup, within a finite p-group. -/
theorem subP [Fact p.Prime] [Finite G] (h : Rules F) (hg : F G) (hp : IsPGroup p G)
    (H : Subgroup G) : F H := by
  have := hp.isNilpotent
  induction H using (wellFounded_gt (α := Subgroup G)).induction with
  | h H ih =>
    by_cases ht : H = ⊤
    · subst H
      exact h.iso Subgroup.topEquiv.symm hg
    let N := normalizer (H : Set G)
    have hlt : H < N := Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr ht)
    have hn : (H.subgroupOf N).Normal := (normal_subgroupOf_iff_le_normalizer hlt.le).mpr le_rfl
    exact h.iso (subgroupOfEquivOfLe hlt.le) (h.normal (ih N hlt) _ hn)

theorem belowP [Fact p.Prime] [Finite G] (h : Rules F) {A : Subgroup G}
    (ha : F A) (hp : IsPGroup p G) (B : Subgroup G) : F (A.subgroupOf B) := by
  let e : B.subgroupOf A ≃* A.subgroupOf B :=
    { toFun := fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact h.iso e (subP h ha (hp.to_subgroup A) _)

/-- If a normal member and a further member generate a p-group, it belongs to F.
Ascend the normalizer chain of the second member. -/
theorem joinP [Fact p.Prime] [Finite G] (h : Rules F) (hp : IsPGroup p G)
    (A B : Subgroup G) [A.Normal] (ha : F A) (hb : F B) (hs : A ⊔ B = ⊤) : F G := by
  have := hp.isNilpotent
  induction B using (wellFounded_gt (α := Subgroup G)).induction with
  | h B ih =>
    by_cases ht : B = ⊤
    · subst B
      exact h.iso Subgroup.topEquiv hb
    let N := normalizer (B : Set G)
    have hlt : B < N := Group.normalizerCondition_of_isNilpotent B (lt_top_iff_ne_top.mpr ht)
    have hn : (B.subgroupOf N).Normal := (normal_subgroupOf_iff_le_normalizer hlt.le).mpr le_rfl
    have hsN : A ⊔ N = ⊤ := top_unique (hs.ge.trans (sup_le_sup_left hlt.le _))
    apply ih N hlt _ hsN
    refine h.join (A.subgroupOf N) (B.subgroupOf N) normal_subgroupOf hn
      (belowP h ha hp N) (h.iso (subgroupOfEquivOfLe hlt.le).symm hb) ?_
    apply (eq_top_iff' _).mpr
    intro x
    obtain ⟨a,hA,b,hB,he⟩ := mem_sup_of_normal_left.mp
      (show x.1 ∈ A ⊔ B by rw [hs]; exact mem_top _)
    have haN : a ∈ N := by
      have hm := N.mul_mem x.property (N.inv_mem (hlt.le hB))
      rwa [← he, mul_inv_cancel_right] at hm
    exact mem_sup_of_normal_left.mpr ⟨⟨a,haN⟩,hA,⟨b,hlt.le hB⟩,hB,Subtype.ext he⟩

theorem piMember (h : Rules F) (hg : F G) (I : Type) [Finite I] : F (I → G) := by
  apply Finite.induction_empty_option (P := fun α => F (α → G)) _ _ _ I
  · intro α β e he
    exact h.iso (show (α → G) ≃* (β → G) from
      { toEquiv := e.arrowCongr (Equiv.refl G)
        map_mul' := fun _ _ => rfl }) he
  · exact h.trivial _
  · intro α _ hα
    let e : (Option α → G) ≃* (α → G) × G :=
      { toFun := fun f => (fun i => f (some i), f none)
        invFun := fun a b => Option.elim b a.2 a.1
        left_inv := by intro f; funext i; cases i <;> rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact h.iso e.symm (h.prod hα hg)

theorem wreath [Fact p.Prime] [Finite G] {P : Type} [Group P] [Finite P] (h : Rules F)
    (hg : F G) (hp : F P) (hpg : IsPGroup p G) (hpc : Nat.card P = p) :
    F (G ≀ᵣ P) := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hpg
  have hs : IsPGroup p (G ≀ᵣ P) :=
    IsPGroup.of_card (n := k * p + 1) (by
      rw [RegularWreathProduct.card, hk, hpc, pow_succ, pow_mul])
  let i : (P → G) →* (G ≀ᵣ P) :=
    { toFun := fun f => ⟨f,1⟩
      map_one' := rfl
      map_mul' := by intros; ext <;> simp }
  let j := (RegularWreathProduct.inl : P →* (G ≀ᵣ P))
  have hi : Function.Injective i := fun _ _ he => congrArg RegularWreathProduct.left he
  have hj : Function.Injective j := fun _ _ he => congrArg RegularWreathProduct.right he
  have hn : i.range.Normal := by
    have he : i.range = (RegularWreathProduct.rightHom : (G ≀ᵣ P) →* P).ker := by
      ext x
      constructor
      · rintro ⟨f,rfl⟩
        rfl
      · intro hx
        exact ⟨x.left, RegularWreathProduct.ext rfl (show x.right = 1 from hx).symm⟩
    rw [he]
    infer_instance
  refine joinP h hs i.range j.range (h.iso (MonoidHom.ofInjective hi) (piMember h hg P))
    (h.iso (MonoidHom.ofInjective hj) hp) ?_
  apply (eq_top_iff' _).mpr
  intro x
  have he : i x.left * j x.right = x := by ext <;> simp [i,j]
  exact he ▸ mul_mem_sup (show i x.left ∈ i.range from ⟨_,rfl⟩)
      (show j x.right ∈ j.range from ⟨_,rfl⟩)

theorem iterated [Fact p.Prime] {P : Type} [Group P] [Finite P] (h : Rules F)
    (hp : F P) (hpc : Nat.card P = p) (n : ℕ) : F (IteratedWreathProduct P n) := by
  induction n with
  | zero =>
    change F PUnit.{1}
    exact h.one
  | succ n ih =>
    have hs : IsPGroup p (IteratedWreathProduct P n) :=
      IsPGroup.of_card (n := ∑ i ∈ Finset.range n, p ^ i)
        (by rw [IteratedWreathProduct.card, hpc])
    exact wreath h ih hp hs hpc

end K1829.PrimeAux

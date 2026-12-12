import Merzlyakov.Defs

set_option autoImplicit false

namespace Merzlyakov

universe u

variable {X : GClass.{u}} {A B : Type u} [Group A] [Group B]

/-- A single common test into a copy of B suffices to put B in X. -/
private theorem mem_of_common (hX : Hereditary X)
    (h : Residual true (meet X (Copies B)) A) (a : A) (ha : a ≠ 1) : X B := by
  obtain ⟨C, _, ⟨hC, ⟨e⟩⟩, _⟩ := h a ha
  exact hX B C hC e.symm.toMonoidHom e.symm.injective

private theorem mem_of_copy_tests (hX : Hereditary X) (h0 : HasTrivial X)
    (hc : ∀ (T : Type u) [Group T], Works true X (Copies T))
    (h : Residual true X A) : X A := by
  by_cases ht : ∀ a : A, a = 1
  · exact h0 A ⟨fun a b => (ht a).trans (ht b).symm⟩
  obtain ⟨a, ha⟩ := not_forall.mp ht
  have r : Residual true (Copies A) A := by
    intro g hg
    exact ⟨A, inferInstance, ⟨MulEquiv.refl A⟩, MonoidHom.id A,
      fun _ b => ⟨b, rfl⟩, hg⟩
  exact mem_of_common hX (hc A A h r) a ha

private theorem products_of_copy_tests (hX : Hereditary X) (h0 : HasTrivial X)
    (hc : ∀ (T : Type u) [Group T], Works true X (Copies T)) : Products X := by
  classical
  intro I G _ hG
  apply mem_of_copy_tests hX h0 hc
  intro g hg
  have h : ¬ ∀ i, g i = 1 := fun h => hg (funext h)
  obtain ⟨i, hi⟩ := not_forall.mp h
  let p : (∀ i, G i) →* G i :=
    { toFun := fun a => a i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨G i, inferInstance, hG i, p, ?_, hi⟩
  intro _ b
  refine ⟨Function.update (1 : ∀ i, G i) i b, ?_⟩
  change Function.update (1 : ∀ i, G i) i b i = b
  exact Function.update_self _ _ _

/-- The map and its composite with the swap have disjoint kernels off the identity. -/
private theorem square_tests (hB : X B) (f : A × A →* B)
    (hf : Function.Surjective f) (h1 : ∀ z, f z = 1 → z.1 = 1) :
    Residual true X (A × A) := by
  intro z hz
  by_cases h : z.1 = 1
  · let s : A × A →* A × A :=
      { toFun := fun a => (a.2, a.1)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨B, inferInstance, hB, f.comp s, ?_, ?_⟩
    · intro _ b
      obtain ⟨a, ha⟩ := hf b
      exact ⟨(a.2, a.1), ha⟩
    · intro he
      exact hz (Prod.ext h (h1 (s z) he))
  · exact ⟨B, inferInstance, hB, f, fun _ => hf, fun he => h (h1 z he)⟩

private theorem images_of_copy_tests (hX : Hereditary X) (h0 : HasTrivial X)
    (hc : ∀ (T : Type u) [Group T], Works true X (Copies T)) : Images X := by
  intro H K _ _ hH q hq
  by_cases ht : ∀ k : K, k = 1
  · exact h0 K ⟨fun a b => (ht a).trans (ht b).symm⟩
  obtain ⟨k, hk⟩ := not_forall.mp ht
  obtain ⟨a, ha⟩ := hq k
  have hn : (a, (1 : H)) ≠ 1 := by
    intro e
    have he : a = 1 := congrArg Prod.fst e
    exact hk (ha.symm.trans ((congrArg q he).trans q.map_one))
  let p : H × H →* H :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have r : Residual true X (H × H) :=
    square_tests hH p (fun b => ⟨(b, 1), rfl⟩) (fun _ h => h)
  let f : H × H →* H × K :=
    { toFun := fun z => (z.1, q z.2)
      map_one' := Prod.ext rfl q.map_one
      map_mul' := fun z w => Prod.ext rfl (q.map_mul z.2 w.2) }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨b, hb⟩ := hq z.2
    exact ⟨(z.1, b), Prod.ext rfl hb⟩
  have s : Residual true (Copies (H × K)) (H × H) :=
    square_tests (X := Copies (H × K)) ⟨MulEquiv.refl _⟩ f hf
      (fun _ h => congrArg Prod.fst h)
  have hHK : X (H × K) := mem_of_common hX (hc (H × K) (H × H) r s) _ hn
  let incl : K →* H × K :=
    { toFun := fun b => (1, b)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext (one_mul (1 : H)).symm rfl }
  exact hX K (H × K) hHK incl (fun _ _ h => congrArg Prod.snd h)

/-- The product indexed by nonidentity elements is in the original universe. -/
private theorem mem_of_diagonal (hX : Hereditary X) (hp : Products X)
    (r : Residual true X A) : X A := by
  let I := {g : A // g ≠ 1}
  let G (i : I) : Type u := Classical.choose (r i.val i.property)
  let grp (i : I) : Group (G i) :=
    Classical.choose (Classical.choose_spec (r i.val i.property))
  have tests (i : I) : X (G i) ∧ ∃ f : A →* G i, Valid true f ∧ f i.val ≠ 1 :=
    Classical.choose_spec (Classical.choose_spec (r i.val i.property))
  let f (i : I) : A →* G i := Classical.choose (tests i).2
  let F : A →* (∀ i, G i) :=
    { toFun := fun a i => f i a
      map_one' := funext fun i => (f i).map_one
      map_mul' := fun a b => funext fun i => (f i).map_mul a b }
  refine hX A (∀ i, G i) (hp I G (fun i => (tests i).1)) F ?_
  intro a b h
  by_contra hne
  let i : I := ⟨a / b, fun he => hne (div_eq_one.mp he)⟩
  have he : f i a = f i b := congrFun h i
  have hsep : f i (a / b) ≠ 1 := (Classical.choose_spec (tests i).2).2
  apply hsep
  rw [map_div]
  exact div_eq_one.mpr he

private theorem works_of_closure (hX : Hereditary X) (hp : Products X)
    (hi : Images X) (Y : GClass.{u}) : Works true X Y := by
  intro G _ r s g hg
  obtain ⟨K, _, hK, f, hf, hfg⟩ := s g hg
  exact ⟨K, inferInstance, ⟨hi G K (mem_of_diagonal hX hp r) f (hf rfl), hK⟩, f, hf, hfg⟩

/-- Theorem 2. Testing all single isomorphism classes suffices for hereditary X. -/
theorem hereditary_iff (X : GClass.{u}) (hX : Hereditary X) (h0 : HasTrivial X) :
    ((∀ Y : GClass.{u}, Works true X Y) ↔
      ∀ (A : Type u) [Group A], Works true X (Copies A)) ∧
    ((∀ (A : Type u) [Group A], Works true X (Copies A)) ↔ Products X ∧ Images X) := by
  have forward (hc : ∀ (T : Type u) [Group T], Works true X (Copies T)) :
      Products X ∧ Images X :=
    ⟨products_of_copy_tests hX h0 hc, images_of_copy_tests hX h0 hc⟩
  exact ⟨⟨fun h A _ => h (Copies A),
    fun h => works_of_closure hX (forward h).1 (forward h).2⟩,
    ⟨forward, fun h A _ => works_of_closure hX h.1 h.2 (Copies A)⟩⟩

end Merzlyakov

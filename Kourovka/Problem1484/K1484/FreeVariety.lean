import K1484.Free

/-! The group of word functions is relatively free in the equational class
defined by the identities of G. Bases in this model can equivalently be
defined by their universal property, without mentioning automorphisms. -/

namespace K1484

variable {G : Type} [Group G] {K : Type*} [Group K] {n m : ℕ}

/-- A finite-variable group identity, represented by a pair of words. -/
def HoldsIdentity (K : Type*) [Group K] {n : ℕ} (u v : FreeGroup (Fin n)) : Prop :=
  ∀ x : Fin n → K, FreeGroup.lift x u = FreeGroup.lift x v

/-- The variety defined by all the group identities of G. -/
def InVariety (G : Type*) (K : Type*) [Group G] [Group K] : Prop :=
  ∀ (n : ℕ) (u v : FreeGroup (Fin n)), HoldsIdentity G u v → HoldsIdentity K u v

theorem InVariety.self (G : Type*) [Group G] : InVariety G G :=
  fun _ _ _ h => h

/-- Interpret an ordinary group word in the relatively free group. -/
def wordOf (G : Type) [Group G] (n : ℕ) : FreeGroup (Fin n) →* F G n :=
  FreeGroup.lift (gen G)

@[simp] theorem wordOf_of (G : Type) [Group G] (i : Fin n) :
    wordOf G n (FreeGroup.of i) = gen G i := FreeGroup.lift_apply_of

theorem wordOf_surjective (G : Type) [Group G] (n : ℕ) :
    Function.Surjective (wordOf G n) := by
  intro w
  induction w using word_induction with
  | generator i => exact ⟨FreeGroup.of i, wordOf_of G i⟩
  | one => exact ⟨1, map_one _⟩
  | mul a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u * v, map_mul _ _ _⟩
  | inv a ha =>
    obtain ⟨u, rfl⟩ := ha
    exact ⟨u⁻¹, map_inv _ _⟩

theorem map_lift_word {A : Type*} {B : Type*} [Group A] [Group B] (p : A →* B)
    (x : Fin n → A) (u : FreeGroup (Fin n)) :
    p (FreeGroup.lift x u) = FreeGroup.lift (p ∘ x) u :=
  FreeGroup.lift_unique (p.comp (FreeGroup.lift x)) (fun i => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl)

@[simp] theorem wordOf_apply (u : FreeGroup (Fin n)) (x : Fin n → G) :
    (wordOf G n u).val x = FreeGroup.lift x u :=
  map_lift_word (wordEval x) (gen G) u

theorem wordOf_eq_iff (G : Type) [Group G] (u v : FreeGroup (Fin n)) :
    wordOf G n u = wordOf G n v ↔ HoldsIdentity G u v := by
  constructor
  · intro h x
    rw [← wordOf_apply, ← wordOf_apply, h]
  · intro h
    apply word_ext
    intro x
    rw [wordOf_apply, wordOf_apply]
    exact h x

/-- As a subgroup of a direct power of G, F obeys every identity of G. -/
theorem F_inVariety (G : Type) [Group G] (n : ℕ) : InVariety G (F G n) := by
  intro m u v huv x
  apply word_ext
  intro y
  change wordEval y (FreeGroup.lift x u) = wordEval y (FreeGroup.lift x v)
  rw [map_lift_word, map_lift_word]
  exact huv _

theorem wordOf_eq_iff_all (G : Type) [Group G] (u v : FreeGroup (Fin n)) :
    wordOf G n u = wordOf G n v ↔
      ∀ (K : Type) [Group K], InVariety G K → HoldsIdentity K u v := by
  rw [wordOf_eq_iff]
  exact ⟨fun h _ _ hK => hK n u v h, fun h => h G (InVariety.self G)⟩

/-- Every assignment of the generators to a member of the variety extends
uniquely to a homomorphism. The choice of a representing word is immaterial. -/
theorem free_universal (hK : InVariety G K) (x : Fin n → K) :
    ∃! p : F G n →* K, ∀ i, p (gen G i) = x i := by
  have surj : ∀ w : F G n, ∃ u, wordOf G n u = w := wordOf_surjective G n
  choose rep hrep using surj
  let f : F G n → K := fun w => FreeGroup.lift x (rep w)
  have compat (u : FreeGroup (Fin n)) : f (wordOf G n u) = FreeGroup.lift x u :=
    hK n _ u ((wordOf_eq_iff G _ _).mp (hrep (wordOf G n u))) x
  have f1 : f 1 = 1 := by
    simpa only [map_one] using compat 1
  have fm : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    obtain ⟨u, rfl⟩ := wordOf_surjective G n a
    obtain ⟨v, rfl⟩ := wordOf_surjective G n b
    rw [← map_mul, compat, compat, compat, map_mul]
  let p : F G n →* K := { toFun := f, map_one' := f1, map_mul' := fm }
  have hp (i : Fin n) : p (gen G i) = x i := by
    change f (gen G i) = x i
    rw [← wordOf_of, compat, FreeGroup.lift_apply_of]
  exact ⟨p, hp, fun q hq => word_hom_ext (fun i => (hq i).trans (hp i).symm)⟩

/-- Conversely, the existence of all extensions characterizes membership in
the variety, even if one does not assume uniqueness. -/
theorem inVariety_iff_extensions :
    InVariety G K ↔ ∀ (n : ℕ) (x : Fin n → K), ∃ p : F G n →* K, ∀ i, p (gen G i) = x i := by
  constructor
  · exact fun h _ x => (free_universal h x).exists
  · intro h n u v huv x
    obtain ⟨p, hp⟩ := h n x
    have comp (w : FreeGroup (Fin n)) : p (wordOf G n w) = FreeGroup.lift x w :=
      FreeGroup.lift_unique (p.comp (wordOf G n)) (fun i => by
        rw [MonoidHom.comp_apply, wordOf_of, hp])
    rw [← comp, ← comp, (wordOf_eq_iff G u v).mpr huv]

/-- Universal characterization of a specified tuple as a basis in var(G). -/
def IsFreeBasis (G : Type) [Group G] {A : Type} [Group A] {n : ℕ} (b : Fin n → A) : Prop :=
  InVariety G A ∧ ∀ (K : Type) [Group K], InVariety G K → ∀ x : Fin n → K,
    ∃! p : A →* K, ∀ i, p (b i) = x i

theorem gen_isFreeBasis (G : Type) [Group G] (n : ℕ) :
    IsFreeBasis G (fun i : Fin n => gen G i) :=
  ⟨F_inVariety G n, fun _ _ hK x => free_universal hK x⟩

theorem isFreeBasis_iff (b : Fin n → F G n) :
    IsFreeBasis G b ↔ ∃ e : F G n ≃* F G n, ∀ i, e (gen G i) = b i := by
  constructor
  · intro hb
    obtain ⟨p, hp, _⟩ := free_universal (F_inVariety G n) b
    obtain ⟨q, hq, _⟩ := hb.2 (F G n) (F_inVariety G n) (gen G)
    have left : q.comp p = MonoidHom.id (F G n) := by
      apply word_hom_ext
      intro i
      rw [MonoidHom.comp_apply, hp, hq]
      rfl
    have right : p.comp q = MonoidHom.id (F G n) := by
      apply (hb.2 (F G n) (F_inVariety G n) b).unique
      · intro i
        rw [MonoidHom.comp_apply, hq, hp]
      · exact fun _ => rfl
    exact ⟨{ toFun := p, invFun := q,
             left_inv := fun a => DFunLike.congr_fun left a,
             right_inv := fun a => DFunLike.congr_fun right a,
             map_mul' := p.map_mul }, hp⟩
  · rintro ⟨e, he⟩
    refine ⟨F_inVariety G n, ?_⟩
    intro K _ hK x
    obtain ⟨p, hp, up⟩ := free_universal hK x
    refine ⟨p.comp e.symm.toMonoidHom, ?_, ?_⟩
    · intro i
      change p (e.symm (b i)) = x i
      rw [← he, e.symm_apply_apply, hp]
    · intro q hq
      have h : q.comp e.toMonoidHom = p := by
        apply up
        intro i
        change q (e (gen G i)) = x i
        rw [he, hq]
      apply MonoidHom.ext
      intro w
      change q w = p (e.symm w)
      rw [← h]
      change q w = q (e (e.symm w))
      rw [e.apply_symm_apply]

theorem primitive_iff_basis (w : F G n) :
    Primitive w ↔ ∃ b : Fin n → F G n, IsFreeBasis G b ∧ ∃ i, b i = w := by
  constructor
  · rintro ⟨i, e, he⟩
    exact ⟨fun j => e (gen G j), (isFreeBasis_iff _).mpr ⟨e, fun _ => rfl⟩, i, he⟩
  · rintro ⟨b, hb, i, hi⟩
    obtain ⟨e, he⟩ := (isFreeBasis_iff b).mp hb
    exact ⟨i, e, (he i).trans hi⟩

/-- These are genuinely distinct free generators when the variety is nontrivial. -/
theorem gen_injective (G : Type) [Group G] [Nontrivial G] (n : ℕ) :
    Function.Injective (fun i : Fin n => gen G i) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  intro i j hij
  by_contra h
  let x := fun k : Fin n => if k = i then a else b
  have hx : x i = x j := congrArg (fun w : F G n => w.val x) hij
  exact hab (by simpa [x, Ne.symm h] using hx)

theorem gen_closure (G : Type) [Group G] (n : ℕ) :
    Subgroup.closure (Set.range (fun i : Fin n => gen G i)) = ⊤ := by
  apply top_unique
  intro w hw
  clear hw
  induction w using word_induction with
  | generator i => exact Subgroup.subset_closure ⟨i, rfl⟩
  | one => exact Subgroup.one_mem _
  | mul _ _ ha hb => exact Subgroup.mul_mem _ ha hb
  | inv _ ha => exact Subgroup.inv_mem _ ha

theorem nontrivial_of_nonprimitive (i : Fin n) (w : F G n) (hw : ¬ Primitive w) :
    Nontrivial G := by
  rcases subsingleton_or_nontrivial G with h | h
  · exact False.elim (hw ⟨i, MulEquiv.refl _, word_ext fun _ => @Subsingleton.elim G h _ _⟩)
  · exact h

end K1484

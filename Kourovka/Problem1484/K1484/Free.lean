import K1484.FreeCore

/-! Bases and the standard inclusion in the group of word functions. -/
namespace K1484

variable {G : Type} [Group G] {n : ℕ}

/-- Evaluate the image of the distinguished basis under e. -/
def basisWords (e : F G n ≃* F G n) (x : Fin n → G) (i : Fin n) : G :=
  (e (gen G i)).val x

theorem basisWords_isWordMap (e : F G n ≃* F G n) : IsWordMap (basisWords e) :=
  fun i => (e (gen G i)).property

theorem basisWords_map (e : F G n ≃* F G n) (r : G →* G) (x : Fin n → G) :
    basisWords e (r ∘ x) = r ∘ basisWords e x :=
  (basisWords_isWordMap e).map r x

theorem eval_basisWords (e : F G n ≃* F G n) (w : F G n) (x : Fin n → G) :
    w.val (basisWords e x) = (e w).val x := by
  have h : wordEval (basisWords e x) = (wordEval x).comp e.toMonoidHom :=
    word_hom_ext (fun _ => rfl)
  exact DFunLike.congr_fun h w

theorem basisWords_leftInverse (e : F G n ≃* F G n) :
    Function.LeftInverse (basisWords e.symm) (basisWords e) := by
  intro x
  funext i
  change (e.symm (gen G i)).val (basisWords e x) = x i
  rw [eval_basisWords, e.apply_symm_apply, gen_apply]

theorem basisWords_rightInverse (e : F G n ≃* F G n) :
    Function.RightInverse (basisWords e.symm) (basisWords e) :=
  basisWords_leftInverse e.symm

theorem basisWords_bijective (e : F G n ≃* F G n) : Function.Bijective (basisWords e) :=
  ⟨(basisWords_leftInverse e).injective, (basisWords_rightInverse e).surjective⟩

/-- A primitive word can occur in a free basis. -/
def Primitive (w : F G n) : Prop :=
  ∃ (i : Fin n) (e : F G n ≃* F G n), e (gen G i) = w

/-- Interchange two letters. -/
def swapGen (G : Type) [Group G] {n : ℕ} (i j : Fin n) : F G n ≃* F G n :=
  let f := fun (x : Fin n → G) (k : Fin n) => x (Equiv.swap i j k)
  have hf : IsWordMap f := fun k => word_gen G (Equiv.swap i j k)
  have hf₂ : Function.LeftInverse f f := by
    intro x
    funext k
    exact congrArg x (Equiv.swap_apply_self i j k)
  substEquiv f f hf hf hf₂ hf₂

@[simp] theorem swapGen_apply (i j k : Fin n) :
    swapGen G i j (gen G k) = gen G (Equiv.swap i j k) := rfl

theorem primitive_iff (i : Fin n) (w : F G n) :
    Primitive w ↔ ∃ e : F G n ≃* F G n, e (gen G i) = w := by
  constructor
  · rintro ⟨j, e, he⟩
    refine ⟨(swapGen G i j).trans e, ?_⟩
    change e (swapGen G i j (gen G i)) = w
    rw [swapGen_apply, Equiv.swap_apply_left, he]
  · rintro ⟨e, he⟩
    exact ⟨i, e, he⟩

/-- Standard inclusion ignoring the last variable. -/
def incSucc (G : Type) [Group G] (n : ℕ) : F G n →* F G (n+1) :=
  subst (fun x i => x i.castSucc) (fun i => word_gen G i.castSucc)

@[simp] theorem incSucc_apply (w : F G n) (x : Fin (n+1) → G) :
    (incSucc G n w).val x = w.val (x ∘ Fin.castSucc) := rfl

@[simp] theorem incSucc_gen (i : Fin n) :
    incSucc G n (gen G i) = gen G i.castSucc := rfl

theorem incSucc_injective (G : Type) [Group G] (n : ℕ) :
    Function.Injective (incSucc G n) := by
  intro a b h
  apply word_ext
  intro x
  let y : Fin (n+1) → G := Fin.snoc (α := fun _ => G) x 1
  have hy : y ∘ Fin.castSucc = x := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => G) 1 x i
  have h' := congrArg (fun w : F G (n+1) => w.val y) h
  change a.val (y ∘ Fin.castSucc) = b.val (y ∘ Fin.castSucc) at h'
  rwa [hy] at h'

theorem incSucc_range (G : Type) [Group G] (n : ℕ) :
    (incSucc G n).range = Subgroup.closure (Set.range (fun i : Fin n => gen G i.castSucc)) := by
  symm
  apply Subgroup.closure_eq_of_le
  · rintro _ ⟨i, rfl⟩
    exact ⟨gen G i, rfl⟩
  · intro v hv
    obtain ⟨w, rfl⟩ := MonoidHom.mem_range.mp hv
    clear hv
    induction w using word_induction with
    | generator i => exact Subgroup.subset_closure ⟨i, rfl⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a ha => rw [map_inv]; exact Subgroup.inv_mem _ ha

abbrev inc34 (G : Type) [Group G] : F G 3 →* F G 4 := incSucc G 3

theorem inc34_injective (G : Type) [Group G] : Function.Injective (inc34 G) :=
  incSucc_injective G 3

theorem inc34_apply (w : F G 3) (x : Fin 4 → G) :
    (inc34 G w).val x = w.val (x ∘ Fin.castSucc) := rfl

/- Proposed endpoint

∃ (G : Type) (_ : Group G) (h : F G 3),
  ¬ Primitive h ∧
  (∃ α : F G 3 →* F G 3, Function.Injective α ∧ α h = gen G 2) ∧
  (∃ β : F G 4 ≃* F G 4, β (gen G 2) = inc34 G h)

-/

end K1484

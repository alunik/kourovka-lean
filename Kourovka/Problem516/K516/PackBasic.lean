import K516.Finite
import K516.Words

/-! Cyclic block shifts on an arbitrary positive number of blocks. -/

noncomputable section
namespace K516.Pack

variable (m : ℕ) [NeZero m] {A B : Type} [Group A] [Group B]

/-- Left rotation reads position i + b into position i. -/
def act (A : Type) [Group A] : Multiplicative (Fin m) →* MulAut (Fin m → A) where
  toFun b :=
    { toFun := fun v i => v (i + b.toAdd)
      invFun := fun v i => v (i - b.toAdd)
      left_inv := by intro v; funext i; simp
      right_inv := by intro v; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by ext v i; change v (i + 0) = v i; rw [add_zero]
  map_mul' := by
    intros b c
    ext v i
    change v (i + (b.toAdd + c.toAdd)) = v (i + b.toAdd + c.toAdd)
    rw [add_assoc]

@[simp] theorem act_apply (b : Multiplicative (Fin m)) (v : Fin m → A) (i : Fin m) :
    act m A b v i = v (i + b.toAdd) := rfl

abbrev Blocks (A : Type) [Group A] :=
  SemidirectProduct (Fin m → A) (Multiplicative (Fin m)) (act m A)

def map (f : A →* B) : Blocks m A →* Blocks m B where
  toFun z := ⟨fun i => f (z.left i), z.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ => map_one f) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ => map_mul f _ _) rfl

theorem map_injective (f : A →* B) (hf : Function.Injective f) :
    Function.Injective (map m f) := by
  intro t s h
  exact SemidirectProduct.ext
    (funext fun i => hf (congrArg (fun z : Blocks m B => z.left i) h))
    (congrArg (fun z : Blocks m B => z.right) h)

theorem countable [Countable A] : Countable (Blocks m A) := by
  let f : Blocks m A → (Fin m → A) × Multiplicative (Fin m) := fun g => (g.left, g.right)
  have hf : Function.Injective f := fun _ _ e =>
    SemidirectProduct.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact hf.countable

private def split (n : ℕ) : (Fin (n + 1) → A) ≃* A × (Fin n → A) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm
  map_mul' _ _ := rfl

private theorem fp_functions [Group.IsFinitelyPresented A] (n : ℕ) :
    Group.IsFinitelyPresented (Fin n → A) := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    have : Group.IsFinitelyPresented (A × (Fin n → A)) := fp_prod A (Fin n → A)
    exact Group.IsFinitelyPresented.equiv (split n).symm

theorem fp [Group.IsFinitelyPresented A] : Group.IsFinitelyPresented (Blocks m A) := by
  have : Group.IsFinitelyPresented (Fin m → A) := fp_functions m
  exact fp_semidirect (act m A)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Rotate the input vectors, then apply the corresponding base operators.
Each block has an extra scalar so that rotation is visible even when `V` is zero. -/
private def block (r : A →* Module.End ℂ V) :
    Blocks m A →* Module.End ℂ (Fin m → V × ℂ) where
  toFun g :=
    { toFun := fun v i =>
        (r (g.left i) (v (i + g.right.toAdd)).1, (v (i + g.right.toAdd)).2)
      map_add' := by
        intro v w
        funext i
        simp
      map_smul' := by
        intro c v
        funext i
        simp }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change (r 1 (v (i + 0)).1, (v (i + 0)).2) = v i
    rw [map_one, add_zero]
    rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro v
    funext i
    change (r (g.left i * h.left (i + g.right.toAdd))
      (v (i + (g.right.toAdd + h.right.toAdd))).1,
       (v (i + (g.right.toAdd + h.right.toAdd))).2) =
      (r (g.left i) (r (h.left (i + g.right.toAdd))
        (v (i + g.right.toAdd + h.right.toAdd)).1),
       (v (i + g.right.toAdd + h.right.toAdd)).2)
    rw [map_mul, add_assoc]
    rfl

private theorem block_injective {r : A →* Module.End ℂ V} (hr : Function.Injective r) :
    Function.Injective (block m r) := by
  intro g h he
  apply SemidirectProduct.ext
  · funext i
    apply hr
    apply LinearMap.ext
    intro v
    exact congrArg (fun f : Module.End ℂ (Fin m → V × ℂ) =>
      (f (fun _ => (v, 0)) i).1) he
  · have hs := congrArg (fun f : Module.End ℂ (Fin m → V × ℂ) =>
      (f (fun i => (0, if i = g.right.toAdd then 1 else 0)) 0).2) he
    change (if 0 + g.right.toAdd = g.right.toAdd then (1 : ℂ) else 0) =
      (if 0 + h.right.toAdd = g.right.toAdd then 1 else 0) at hs
    apply Multiplicative.toAdd.injective
    by_contra hn
    simp [Ne.symm hn] at hs

end

theorem linear (h : ComplexLinear A) : ComplexLinear (Blocks m A) := by
  obtain ⟨n, ρ, hρ⟩ := h
  let r := (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
  have hr : Function.Injective r :=
    Units.val_injective.comp (Matrix.GeneralLinearGroup.toLin.injective.comp hρ)
  let b := Module.finBasis ℂ (Fin m → (Fin n → ℂ) × ℂ)
  let e := (Matrix.GeneralLinearGroup.toLin' b).symm
  refine ⟨_, e.toMonoidHom.comp (block m r).toHomUnits, e.injective.comp ?_⟩
  intro g k he
  exact block_injective m hr (congrArg Units.val he)

variable {m}

private def single (i : Fin m) : A →* (Fin m → A) where
  toFun a j := if j = i then a else 1
  map_one' := by funext j; simp
  map_mul' := by intro a b; funext j; by_cases h : j = i <;> simp [h]

omit [NeZero m] in
/-- A fixed finite family of computable words can be assembled in the direct product. -/
theorem words {a : ℕ → Fin m → A} (ha : ∀ i, WordSequence fun n => a n i) :
    WordSequence a := by
  have aux (s : Finset (Fin m)) :
      WordSequence fun n i => if i ∈ s then a n i else 1 := by
    induction s using Finset.induction_on with
    | empty => simpa using! WordSequence.const (1 : Fin m → A)
    | @insert i s hi ih =>
      have h : (fun n j => if j ∈ insert i s then a n j else 1) =
          fun n => single i (a n i) * (fun j => if j ∈ s then a n j else 1) := by
        funext n j
        by_cases e : j = i
        · subst j
          simp [single, hi]
        · simp [single, e]
      rw [h]
      exact ((ha i).map (single i)).mul ih
  simpa using aux Finset.univ

/-- The first m entries are placed on separate blocks. -/
def lamps (a : Fin (m + 1) → A) : Blocks m A :=
  ⟨fun i => a i.castSucc, 1⟩

/-- Traversing the closing edge multiplies by the final entry of the tuple. -/
def rotation (a : Fin (m + 1) → A) : Blocks m A :=
  ⟨fun i => if i.val + 1 = m then a (Fin.last m) else 1, Multiplicative.ofAdd 1⟩

theorem lamp_words {a : ℕ → Fin (m + 1) → A} (ha : ∀ i, WordSequence fun n => a n i) :
    WordSequence fun n => lamps (a n) :=
  (words (a := fun n (i : Fin m) => a n i.castSucc)
    (fun i => ha i.castSucc)).map SemidirectProduct.inl

theorem rotation_words {a : ℕ → Fin (m + 1) → A} (ha : ∀ i, WordSequence fun n => a n i) :
    WordSequence fun n => rotation (a n) := by
  let b (n : ℕ) (i : Fin m) := if i.val + 1 = m then a n (Fin.last m) else 1
  have hb : WordSequence b := by
    apply words
    intro i
    by_cases h : i.val + 1 = m
    · simpa [b,h] using ha (Fin.last m)
    · simpa [b,h] using WordSequence.const (1 : A)
  let j : (Fin m → A) →* Blocks m A := SemidirectProduct.inl
  let r : Blocks m A := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have eq : (fun n => rotation (a n)) = fun n => j (b n) * r := by
    funext n
    exact (SemidirectProduct.inl_left_mul_inr_right (rotation (a n))).symm
  rw [eq]
  exact (hb.map j).mul (WordSequence.const r)

end K516.Pack

import K2179.Separation

/-! Aligned charts turn a product of conjugates of request layers into signed
powers on a prefix-free code. Each level set of the exponent is regular. -/
namespace K2179.Layers
open K2179.Sep

variable {ι : Type} {P : ι → Bits ≃ₜ Bits} {U : ι → Code} {p : Word}

def combined (P : ι → Bits ≃ₜ Bits) (U : ι → Code) (p : Word) : Code :=
  {a | ∃ i, a ∈ outputs (P i) (suffixCode (U i) p)}

def Aligned (P : ι → Bits ≃ₜ Bits) (U : ι → Code) (p : Word) : Prop :=
  (∀ i, Straight (P i) p) ∧ Free (combined P U p)

theorem prepare [Finite ι] (fp : ∀ i, FiniteState (P i)) (dp : ∀ i, DensePatches (P i))
    (fu : ∀ i, Free (U i)) (ru : ∀ i, Reg (U i)) (a : Word) :
    ∃ q, Aligned P U (a ++ q) := by
  obtain ⟨q, hs, he⟩ := align_charts P fp dp U fu ru a
  refine ⟨q, hs, ?_⟩
  rintro w ⟨i, _, ⟨u, hu, rfl⟩, hw⟩ v ⟨j, _, ⟨t, ht, rfl⟩, hv⟩ x y e
  rw [← hw, ← hv] at e
  apply prefix_eq
  intro z
  rw [← hw, ← hv, he i j u hu t ht x y e z]

open scoped Classical in
noncomputable def weight (V : ι → Code) (sign : ι → ℤ) (l : List ι) (a : Word) : ℤ :=
  (l.map (fun i => if a ∈ V i then sign i else 0)).sum

theorem magnitude (V : ι → Code) (sign : ι → ℤ) (h : ∀ i, (sign i).natAbs ≤ 1)
    (l : List ι) (a : Word) : (weight V sign l a).natAbs ≤ l.length := by
  classical
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    have hi := h i
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    split <;> omega

/-- There are only finitely many vectors of residual codes. -/
theorem level_regular [Finite ι] (V : ι → Code) (hv : ∀ i, Reg (V i))
    (sign : ι → ℤ) (l : List ι) (k : ℤ) :
    Reg {a | weight V sign l a = k} := by
  classical
  let R := (i : ι) → ↥(Set.range (residual (V i)))
  have _fin (i : ι) : Finite ↥(Set.range (residual (V i))) := (hv i).to_subtype
  let label : R → Code := fun r => {a | weight (fun i => (r i).val) sign l a = k}
  apply (Set.finite_range label).subset
  rintro _ ⟨u, rfl⟩
  refine ⟨fun i => ⟨residual (V i) u, ⟨u, rfl⟩⟩, ?_⟩
  ext a
  rfl

/-- Action of a layer prior to pulling it back by the inverse prefix product. -/
def Acts (L : Code) (f g : Equiv.Perm Bits) : Prop :=
  (∀ u ∈ L, ∀ x, g (front u x) = front u (f x)) ∧
  ∀ y, (¬ ∃ u ∈ L, ∃ x, y = front u x) → g y = y

theorem pullback {L : Code} {f g : Equiv.Perm Bits} (T : Bits ≃ₜ Bits)
    (h : Acts (suffixCode L p) f g) (hs : Straight T p) :
    Acts (outputs T (suffixCode L p)) f (T.toEquiv * g * T.toEquiv⁻¹) := by
  constructor
  · rintro v ⟨u, hu, hv⟩ x
    change T (g (T.symm (front v x))) = _
    rw [← hv, T.symm_apply_apply, h.1 u hu, hv]
  · intro y hy
    change T (g (T.symm y)) = y
    rw [h.2, T.apply_symm_apply]
    rintro ⟨_, ⟨u, hu, rfl⟩, x, hx⟩
    obtain ⟨v, hv⟩ := hs u
    apply hy
    exact ⟨v, ⟨u ++ p, ⟨u, hu, rfl⟩, hv⟩, x, (T.symm_apply_eq.mp hx).trans (hv x)⟩

theorem signed_layers (V : ι → Code) (D : Code) (hd : Free D) (hs : ∀ i, V i ⊆ D)
    (sign : ι → ℤ) (f : Equiv.Perm Bits) (G : ι → Equiv.Perm Bits)
    (hg : ∀ i, Acts (V i) (f ^ sign i) (G i)) (l : List ι) :
    (∀ a ∈ D, ∀ x, (l.map G).prod (front a x) = front a ((f ^ weight V sign l a) x)) ∧
    (∀ y, (¬ ∃ a ∈ D, ∃ x, y = front a x) → (l.map G).prod y = y) := by
  classical
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    constructor
    · intro a ha x
      have hw : weight V sign (i :: l) a =
          (if a ∈ V i then sign i else 0) + weight V sign l a := by simp [weight]
      rw [Equiv.Perm.mul_apply, ih.1 a ha x, hw, zpow_add, Equiv.Perm.mul_apply]
      by_cases h : a ∈ V i
      · simp only [h, ↓reduceIte]
        exact (hg i).1 a h _
      · simp only [h, ↓reduceIte, zpow_zero, Equiv.Perm.one_apply]
        apply (hg i).2
        rintro ⟨u, hu, t, he⟩
        exact h ((hd a ha u (hs i hu) _ t he).symm ▸ hu)
    · intro y hy
      rw [Equiv.Perm.mul_apply, ih.2 y hy]
      apply (hg i).2
      rintro ⟨u, hu, t, he⟩
      exact hy ⟨u, hs i hu, t, he⟩

/-- Once p is chosen, one and the same exponent function works for every
value of f, including values depending on the power to be stored. -/
theorem aligned_product [Finite ι] (ha : Aligned P U p) (fp : ∀ i, FiniteState (P i))
    (ru : ∀ i, Reg (U i)) (sign : ι → ℤ) (hs : ∀ i, (sign i).natAbs ≤ 1) (l : List ι) :
    ∃ m : Word → ℤ, (∀ a, (m a).natAbs ≤ l.length) ∧ (∀ k, Reg {a | m a = k}) ∧
      ∀ (f : Equiv.Perm Bits) (g : ι → Equiv.Perm Bits),
        (∀ i, Acts (suffixCode (U i) p) (f ^ sign i) (g i)) →
        let G := fun i => (P i).toEquiv * g i * (P i).toEquiv⁻¹
        (∀ a ∈ combined P U p, ∀ x, (l.map G).prod (front a x) = front a ((f ^ m a) x)) ∧
        (∀ y, (¬ ∃ a ∈ combined P U p, ∃ x, y = front a x) → (l.map G).prod y = y) := by
  let V := fun i => outputs (P i) (suffixCode (U i) p)
  have hr : ∀ i, Reg (V i) := fun i => ((ru i).suffix p).outputs (P i) (fp i)
  refine ⟨weight V sign l, magnitude V sign hs l, level_regular V hr sign l, ?_⟩
  intro f g hg
  exact signed_layers V _ ha.2 (fun i _ h => ⟨i, h⟩) sign f _
    (fun i => pullback (P i) (hg i) (ha.1 i)) l

#print axioms aligned_product
end K2179.Layers

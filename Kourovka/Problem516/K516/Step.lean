import K516.Schreier

noncomputable section
namespace K516
namespace Schreier

variable {A B : Type*} [Group A] [Group B]

/-- Four letters suffice to avoid any three prescribed underlying letters. -/
private theorem fresh : ∀ a b c : Fin 4, ∃ i : Fin 4, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  decide

/-- A nontrivial kernel contains a word with first and last letters prescribed up to
avoiding one forbidden letter. We conjugate by a letter different from both endpoints. -/
private theorem framed (g : Q →* A) (hg : ¬ Function.Injective g) (bad : Fin 4) :
    ∃ (a : Q) (i : Fin 4), i ≠ bad ∧ g a = 1 ∧
      a.toWord.head? = some (i, true) ∧ a.toWord.getLast? = some (i, false) := by
  rw [injective_iff_map_eq_one] at hg
  push Not at hg
  obtain ⟨z, hz, hne⟩ := hg
  obtain ⟨i, ih, it, ib⟩ := fresh (z.toWord.head?.getD (0, false)).1
    (z.toWord.getLast?.getD (0, false)).1 bad
  have hhead : z.toWord.head? ≠ some (i, false) := by
    intro h
    rw [h] at ih
    exact ih rfl
  have hlast : z.toWord.getLast? ≠ some (i, true) := by
    intro h
    rw [h] at it
    exact it rfl
  have h₁ : (letter i * z).toWord = (i, true) :: z.toWord := by
    change (FreeGroup.mk [(i,true)] * z).toWord = _
    rw [FreeGroup.toWord_mk_mul_eq, Bool.not_true, ite_eq_right hhead]
  have h₂ : (letter i * z).toWord.getLast? ≠ some (i, true) := by
    rw [h₁]
    change ([(i, true)] ++ z.toWord).getLast? ≠ _
    rw [List.getLast?_append_of_ne_nil _ (mt FreeGroup.toWord_eq_nil_iff.mp hne)]
    exact hlast
  have h₃ : (letter i * z * (letter i)⁻¹).toWord =
      (i, true) :: (z.toWord ++ [(i, false)]) := by
    change (letter i * z * FreeGroup.mk [(i,false)]).toWord = _
    rw [FreeGroup.toWord_mul_mk_eq, Bool.not_false, ite_eq_right h₂, h₁, List.concat_eq_append]
    rfl
  refine ⟨letter i * z * (letter i)⁻¹, i, ib, by simp [hz], ?_, ?_⟩
  · rw [h₃]; rfl
  · rw [h₃]
    change ((i,true) :: z.toWord ++ [(i,false)]).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

private theorem product_head {a b : Q} {i j : Fin 4}
    (ha : a.toWord.head? = some (i, true)) (ha' : a.toWord.getLast? = some (i, false))
    (hb : b.toWord.head? = some (j, true)) (hne : i ≠ j) :
    (a * b).toWord.head? = some (i, true) := by
  have hred : FreeGroup.IsReduced (a.toWord ++ b.toWord) := by
    refine List.isChain_append.mpr
      ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, ?_⟩
    simp [ha', hb, hne]
  rw [FreeGroup.toWord_mul, hred.reduce_eq, List.head?_append, ha]
  rfl

/-- Two nontrivial normal kernels in the four-generator free group intersect nontrivially.
Conjugate elements so their distinct first letters survive in products in either order. -/
private theorem joint (g : Q →* A) (h : Q →* B)
    (hg : ¬ Function.Injective g) (hh : ¬ Function.Injective h) :
    ¬ Function.Injective (g.prod h) := by
  obtain ⟨a, i, _, ga, ha, ha'⟩ := framed g hg 0
  obtain ⟨b, j, hji, hb, hb₀, hb'⟩ := framed h hh i
  intro inj
  have eq : a*b = b*a := inj (by simp [ga, hb])
  have hij := product_head ha ha' hb₀ hji.symm
  rw [eq, product_head hb₀ hb' ha hji] at hij
  exact hji (congrArg Prod.fst (Option.some.inj hij))

private theorem shift_noninjective (g : Q →* A) (hg : ¬ Function.Injective g) :
    ¬ Function.Injective (g.comp shift) := by
  intro hinj
  apply hg
  intro a b eq
  obtain ⟨a, rfl⟩ := shift_surjective a
  obtain ⟨b, rfl⟩ := shift_surjective b
  exact congrArg shift (hinj eq)

/-- A free restriction to the three simultaneous readings forces a free first coordinate
even when the three factors have intersecting images under the ambient homomorphism. -/
theorem injective_coordinate (f : W Q →* A) (hf : Function.Injective (f.comp readings)) :
    Function.Injective (f.comp j) := by
  by_contra bad
  let g := f.comp j
  have bad₁ := shift_noninjective g bad
  have bad₂ := shift_noninjective (g.comp shift) bad₁
  have fail := joint g _ bad (joint _ _ bad₁ bad₂)
  rw [injective_iff_map_eq_one] at fail
  push Not at fail
  obtain ⟨z, hz, hne⟩ := fail
  change (f (j z), f (j (shift z)), f (j (shift (shift z)))) = (1,1,1) at hz
  simp only [Prod.mk.injEq] at hz
  apply hne
  apply (injective_iff_map_eq_one _).mp hf
  rw [MonoidHom.comp_apply, readings_eq]
  simp [hz.1, hz.2.1, hz.2.2]

end Schreier

variable {A B : Type*} [Group A] [Group B]

open Schreier

theorem step_backward (f : W A →* B) {p q u v : A}
    (h : FreePair (f (first p q u v)) (f (second p q u v))) :
    FreePair p q ∧ FreePair (f (j u)) (f (j v)) := by
  let g : W Q →* B := f.comp (W.map (FreeGroup.lift ![p,q,u,v]))
  have hinj : Function.Injective (g.comp universal) := by
    have eq : g.comp universal = FreeGroup.lift (fun b : Bool =>
        if b then f (second p q u v) else f (first p q u v)) := by
      apply FreeGroup.ext_hom
      intro b
      cases b <;> simp [g, universal, letter]
    rw [eq]
    exact h
  have hread : Function.Injective (g.comp readings) := by
    rw [← universal_basis]
    exact hinj.comp basis_injective
  have hj := injective_coordinate g hread
  let i : Bool → Fin 4 := fun b => if b then 1 else 0
  let k : Bool → Fin 4 := fun b => if b then 3 else 2
  have hi : Function.Injective i := by intro a b; cases a <;> cases b <;> simp [i]
  have hk : Function.Injective k := by intro a b; cases a <;> cases b <;> simp [k]
  constructor
  · have eq : (g.comp j).comp (FreeGroup.map i) = (f.comp j).comp
        (FreeGroup.lift (fun b : Bool => if b then q else p)) := by
      apply FreeGroup.ext_hom
      intro b
      cases b <;> simp [g, i]
    have hi' : Function.Injective ((g.comp j).comp (FreeGroup.map i)) :=
      hj.comp (FreeGroup.map_injective hi)
    rw [eq] at hi'
    exact fun _ _ he => hi' (congrArg (f.comp j) he)
  · have eq : (g.comp j).comp (FreeGroup.map k) =
        FreeGroup.lift (fun b : Bool => if b then f (j v) else f (j u)) := by
      apply FreeGroup.ext_hom
      intro b
      cases b <;> simp [g, k]
    unfold FreePair
    rw [← eq]
    exact hj.comp (FreeGroup.map_injective hk)

end K516

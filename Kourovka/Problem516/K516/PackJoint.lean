import K516.Basic

/-! A finite family of nontrivial normal kernels in a nonabelian free group
has a nontrivial common kernel. This proof also works for rank two. -/

noncomputable section
namespace K516.Pack

variable {k : ℕ} {A B : Type} [Group A] [Group B]

private theorem surround (g : FreeGroup (Fin k) →* A) {z : FreeGroup (Fin k)}
    (hz : g z = 1) (hne : z ≠ 1) (i : Fin k) (c : Bool)
    (hhead : z.toWord.head? ≠ some (i, !c)) (hlast : z.toWord.getLast? ≠ some (i, c)) :
    ∃ a, g a = 1 ∧ a.toWord.head? = some (i, c) ∧ a.toWord.getLast? = some (i, !c) := by
  let t := FreeGroup.mk [(i,c)]
  have h₁ : (t * z).toWord = (i,c) :: z.toWord := by
    rw [show t = FreeGroup.mk [(i,c)] from rfl, FreeGroup.toWord_mk_mul_eq, ite_eq_right hhead]
  have h₂ : (t * z).toWord.getLast? ≠ some (i, c) := by
    rw [h₁]
    change ([(i,c)] ++ z.toWord).getLast? ≠ _
    rw [List.getLast?_append_of_ne_nil _ (mt FreeGroup.toWord_eq_nil_iff.mp hne)]
    exact hlast
  have h₃ : (t * z * t⁻¹).toWord = (i,c) :: (z.toWord ++ [(i,!c)]) := by
    change (t * z * FreeGroup.mk [(i,!c)]).toWord = _
    rw [FreeGroup.toWord_mul_mk_eq, Bool.not_not, ite_eq_right h₂, h₁, List.concat_eq_append]
    rfl
  refine ⟨t * z * t⁻¹, by simp [hz], ?_, ?_⟩
  · rw [h₃]; rfl
  · rw [h₃]
    change ((i,c) :: z.toWord ++ [(i,!c)]).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

/-- First choose a signed letter avoiding cancellation. A second conjugation
can prescribe the index of the outermost letter, if needed. -/
private theorem framed (hk : 2 ≤ k) (g : FreeGroup (Fin k) →* A)
    (hg : ¬ Function.Injective g) (i : Fin k) :
    ∃ (a : FreeGroup (Fin k)) (c : Bool), g a = 1 ∧
      a.toWord.head? = some (i, c) ∧ a.toWord.getLast? = some (i, !c) := by
  rw [injective_iff_map_eq_one] at hg
  push Not at hg
  obtain ⟨z, hz, hne⟩ := hg
  let s : Finset (Fin k × Bool) :=
    {((z.toWord.head?.getD (i, false)).1, !(z.toWord.head?.getD (i, false)).2),
      z.toWord.getLast?.getD (i, false)}
  have hs : s.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have hlt : s.card < (Finset.univ : Finset (Fin k × Bool)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨⟨j,c⟩, -, h⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hhead : z.toWord.head? ≠ some (j, !c) := by
    intro e
    apply h
    simp [s, e]
  have hlast : z.toWord.getLast? ≠ some (j, c) := by
    intro e
    apply h
    simp [s, e]
  obtain ⟨a, ha, hf, hl⟩ := surround g hz hne j c hhead hlast
  by_cases e : j = i
  · subst j
    exact ⟨a,c,ha,hf,hl⟩
  have hne' : a ≠ 1 := by
    rintro rfl
    simp at hf
  obtain ⟨b, hb, hf', hl'⟩ := surround g ha hne' i true
    (by simp [hf,e]) (by simp [hl,e])
  exact ⟨b, true, hb, hf', hl'⟩

private theorem product_head {a b : FreeGroup (Fin k)} {i j : Fin k} {c d : Bool}
    (ha : a.toWord.head? = some (i, c)) (ha' : a.toWord.getLast? = some (i, !c))
    (hb : b.toWord.head? = some (j, d)) (hne : i ≠ j) :
    (a * b).toWord.head? = some (i, c) := by
  have hred : FreeGroup.IsReduced (a.toWord ++ b.toWord) := by
    refine List.isChain_append.mpr
      ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, ?_⟩
    simp [ha', hb, hne]
  rw [FreeGroup.toWord_mul, hred.reduce_eq, List.head?_append, ha]
  rfl

private theorem joint (hk : 2 ≤ k) (g : FreeGroup (Fin k) →* A)
    (h : FreeGroup (Fin k) →* B) (hg : ¬ Function.Injective g) (hh : ¬ Function.Injective h) :
    ¬ Function.Injective (g.prod h) := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hji : j ≠ i := by simp [j,i]
  obtain ⟨a, _, ga, ha, ha'⟩ := framed hk g hg i
  obtain ⟨b, _, hb, hb₀, hb'⟩ := framed hk h hh j
  intro inj
  have eq : a*b = b*a := inj (by simp [ga, hb])
  have hij := product_head ha ha' hb₀ hji.symm
  rw [eq, product_head hb₀ hb' ha hji] at hij
  exact hji (congrArg Prod.fst (Option.some.inj hij))

/-- A jointly faithful finite family must have a faithful component. -/
theorem exists_injective {ι : Type} [Fintype ι] (hk : 2 ≤ k)
    (g : ι → FreeGroup (Fin k) →* A) (h : Function.Injective (MonoidHom.pi g)) :
    ∃ i, Function.Injective (g i) := by
  classical
  by_contra! bad
  have fail (s : Finset ι) :
      ¬ Function.Injective (MonoidHom.pi (fun i : s => g i.val)) := by
    induction s using Finset.induction_on with
    | empty =>
      intro hinj
      apply FreeGroup.of_ne_one (⟨0, by omega⟩ : Fin k)
      apply hinj
      funext i
      exact (Finset.notMem_empty _ i.property).elim
    | @insert i s _ ih =>
      intro hinj
      apply joint hk (g i) _ (bad i) ih
      intro a b e
      apply hinj
      funext j
      rcases Finset.mem_insert.mp j.property with hj | hj
      · change g j.val a = g j.val b
        rw [hj]
        exact congrArg Prod.fst e
      · exact congrFun (congrArg Prod.snd e) (⟨j.val,hj⟩ : s)
  apply fail Finset.univ
  intro a b e
  apply h
  funext i
  exact congrFun e ⟨i, Finset.mem_univ i⟩

end K516.Pack

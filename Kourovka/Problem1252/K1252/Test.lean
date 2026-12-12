import K1252.Form

/-! A local sign predicate for all chains, allowing equalities. -/
set_option autoImplicit false
noncomputable section
namespace K1252
open Set
variable {ι κ : Type} {D E : Type} [LinearOrder D] [LinearOrder E]

def wlen (w : FreeGroup ι) : ℕ := @FreeGroup.norm ι (Classical.decEq ι) w

@[simp] theorem wlen_of (i : ι) : wlen (FreeGroup.of i) = 1 := by
  classical
  unfold wlen
  exact FreeGroup.norm_of i

@[simp] theorem wlen_inv (w : FreeGroup ι) : wlen w⁻¹ = wlen w := by
  classical
  unfold wlen
  exact FreeGroup.norm_inv_eq

def Agree (L : ℕ) (X : ι → Perm D) (p : D) (Y : ι → Perm E) (q : E) : Prop :=
  ∀ w, wlen w ≤ L → (walk X p w ≤ p ↔ walk Y q w ≤ q)

abbrev PointTest (ι : Type) :=
  ∀ {D : Type} [LinearOrder D], (ι → Perm D) → D → Prop

def LocalAt (L : ℕ) (P : PointTest ι) : Prop :=
  ∀ {D E : Type} [LinearOrder D] [LinearOrder E]
    (X : ι → Perm D) (p : D) (Y : ι → Perm E) (q : E),
      Agree L X p Y q → (P X p ↔ P Y q)

def Tests (T : κ → Term ι) (S : ι → Term κ) (P : PointTest κ) : Prop :=
  ∀ {D : Type} [LinearOrder D] (Y : κ → Perm D),
    run T (run S Y) = Y ↔ ∀ q, P Y q

def Term.subst (S : ι → Term κ) : Term ι → Term κ
  | .var i => S i
  | .one => .one
  | .mul a b => .mul (a.subst S) (b.subst S)
  | .inv a => .inv (a.subst S)
  | .sup a b => .sup (a.subst S) (b.subst S)
  | .inf a b => .inf (a.subst S) (b.subst S)

theorem Term.eval_subst {G : Type} [Group G] [Lattice G] (t : Term ι) (S : ι → Term κ)
    (X : κ → G) : (t.subst S).eval X = t.eval (run S X) := by
  induction t <;> simp_all only [subst, eval, run]

theorem Term.local_eq (t : Term ι) (i : ι) :
    ∃ L, LocalAt L (ι := ι) (fun X p => act p (t.eval X) = act p (X i)) := by
  let W := insert (FreeGroup.of i) t.form.words
  have hf : W.Finite := t.form.finite_words.insert _
  let F : FreeGroup ι × FreeGroup ι → ℕ := fun z => wlen (z.1 * z.2⁻¹)
  obtain ⟨L,hl⟩ := ((hf.prod hf).image F).bddAbove
  refine ⟨L,?_⟩
  intro D E _ _ X p Y q h
  have hc (u) (hu : u ∈ W) (v) (hv : v ∈ W) :
      walk X p u ≤ walk X p v ↔ walk Y q u ≤ walk Y q v := by
    rw [walk_sign, walk_sign]
    exact h _ (hl (mem_image_of_mem F (show (u,v) ∈ W ×ˢ W from ⟨hu,hv⟩)))
  obtain ⟨u, hu, hX, hY⟩ := t.form.choose_same X p Y q
    (fun w hw z hz => hc w (mem_insert_of_mem _ hw) z (mem_insert_of_mem _ hz))
  rw [Term.eval_form] at hX hY
  have hu' : u ∈ W := mem_insert_of_mem _ hu
  have hi : FreeGroup.of i ∈ W := mem_insert _ _
  change act p (t.eval X) = act p (X i) ↔ act q (t.eval Y) = act q (Y i)
  rw [hX, hY, ← walk_of X p, ← walk_of Y q, le_antisymm_iff, le_antisymm_iff]
  exact and_congr (hc u hu' _ hi) (hc _ hi u hu')

theorem exists_test [Finite κ] (T : κ → Term ι) (S : ι → Term κ) :
    ∃ (L : ℕ) (P : PointTest κ), LocalAt L P ∧ Tests T S P := by
  let P : PointTest κ := fun Y p => ∀ i, act p (((T i).subst S).eval Y) = act p (Y i)
  choose l hl using fun i => ((T i).subst S).local_eq i
  obtain ⟨L,hL⟩ := (finite_range l).bddAbove
  refine ⟨L,P,?_,?_⟩
  · intro D E _ _ X p Y q he
    exact forall_congr' fun i => hl i X p Y q fun w hw =>
      he w (hw.trans (hL (mem_range_self i)))
  · intro D _ Y
    constructor
    · intro h p i
      rw [Term.eval_subst]
      exact congrArg (act p) (congrFun h i)
    · intro h
      funext i
      apply perm_ext
      intro p
      exact (congrArg (act p) ((T i).eval_subst S Y)).symm.trans (h p i)
end K1252

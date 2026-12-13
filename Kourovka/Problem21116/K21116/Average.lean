import K21116.Basic

/-! Average each locally constant function on any finite level that determines it. -/
namespace K21116
noncomputable section
open scoped Classical BigOperators

private abbrev AvgPrefix (X : ℕ → Type) (n : ℕ) := (i : Fin n) → X i.val

variable {X : ℕ → Type} [∀ i, Nontrivial (X i)] {n : ℕ}

private def padPrefix (u : AvgPrefix X n) : Path X :=
  fun i => if hi : i < n then u ⟨i, hi⟩ else Classical.arbitrary (X i)

private lemma padPrefix_eq (u : AvgPrefix X n) (i : ℕ) (hi : i < n) :
    padPrefix u i = u ⟨i, hi⟩ := dite_eq_left hi

variable [∀ i, Fintype (X i)]

private def levelMean (n : ℕ) (f : Path X → ℝ) : ℝ :=
  𝔼 u : AvgPrefix X n, f (padPrefix u)

/-- Separating the last coordinate makes the inner average independent of it. -/
private lemma levelMean_succ {f : Path X → ℝ} (hf : ∀ x y, Same n x y → f x = f y) :
    levelMean (n+1) f = levelMean n f := by
  unfold levelMean
  calc
    _ = 𝔼 z : X n × AvgPrefix X n, f (padPrefix z.2) := by
      apply Fintype.expect_equiv (Fin.snocEquiv (fun j : Fin (n+1) => X j.val)).symm
      intro u
      apply hf
      intro i hi
      rw [padPrefix_eq u i (Nat.lt_succ_of_lt hi), padPrefix_eq _ i hi]
      rfl
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      exact Fintype.expect_const (ι := X n) (𝔼 u : AvgPrefix X n, f (padPrefix u))

private lemma levelMean_refine {f : Path X → ℝ} (hf : ∀ x y, Same n x y → f x = f y)
    {m : ℕ} (hnm : n ≤ m) : levelMean n f = levelMean m f := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    exact ih.trans (levelMean_succ (n := m) (f := f)
      (fun x y hxy => hf x y fun i hi => hxy i (lt_of_lt_of_le hi h))).symm

/-- A prefix-preserving path permutation induces a bijection on each level. -/
private lemma levelMean_perm {f : Path X → ℝ} (hf : ∀ x y, Same n x y → f x = f y)
    {p : Perm X} (hp : Preserves p) :
    (𝔼 u : AvgPrefix X n, f (p (padPrefix u))) = levelMean n f := by
  let t : AvgPrefix X n → AvgPrefix X n := fun u i => p (padPrefix u) i.val
  have ht : Function.Injective t := by
    intro u v huv
    have h : Same n (padPrefix u) (padPrefix v) :=
      (hp n _ _).mp (fun i hi => congrFun huv ⟨i, hi⟩)
    funext i
    simpa only [padPrefix_eq _ _ i.isLt] using h i i.isLt
  apply Fintype.expect_bijective t (Finite.injective_iff_bijective.mp ht)
  intro u
  apply hf
  intro i hi
  exact (padPrefix_eq (t u) i hi).symm

theorem averaging (X : ℕ → Type) [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)] :
    ∃ A : (Path X → ℝ) → ℝ, (∀ r : ℝ, A (fun _ => r) = r) ∧
      ∀ (f g h : Path X → ℝ), Local f → Local g → Local h → ∀ p : Perm X, Preserves p →
        ∀ d : ℝ, (∀ x, |h x - f (p x) - g x| ≤ d) → |A h - A f - A g| ≤ d := by
  refine ⟨fun f => if hf : Local f then levelMean hf.choose f else 0, ?_, ?_⟩
  · intro r
    have hr : Local (X := X) (fun _ => r) := ⟨0, fun _ _ _ => rfl⟩
    simp only [dite_eq_left hr]
    unfold levelMean
    rw [Finset.expect_const Finset.univ_nonempty]
  intro f g h hf hg hh p hp d hd
  let m := max hf.choose (max hg.choose hh.choose)
  have hfm : hf.choose ≤ m := le_max_left _ _
  have hgm : hg.choose ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hhm : hh.choose ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm : ∀ x y, Same m x y → f x = f y :=
    fun x y hxy => hf.choose_spec x y fun i hi => hxy i (lt_of_lt_of_le hi hfm)
  simp only [dite_eq_left hh, dite_eq_left hf, dite_eq_left hg]
  rw [levelMean_refine hh.choose_spec hhm,
    levelMean_refine hf.choose_spec hfm, levelMean_refine hg.choose_spec hgm,
    ← levelMean_perm hm hp]
  unfold levelMean
  rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty (fun u _ => hd (padPrefix u)))

end
end K21116

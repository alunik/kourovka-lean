import K516.GraphDef

/-!
Each vertex has two coordinates, one for each signed letter. A reflection
changes just its own coordinate, using the coordinates of its neighbours.
The two signs at a vertex are always neighbours. Between different vertices
we put a neighbour relation exactly when the generators do not commute.
-/

noncomputable section
namespace K516.Graph

open scoped Classical

variable {ι : Type} (R : ι → ι → Prop)

abbrev Sign (ι : Type) := ι × Bool
abbrev Space (ι : Type) := Sign ι → ℂ

def flip (a : Sign ι) : Sign ι := (a.1, !a.2)

@[simp] theorem flip_flip (a : Sign ι) : flip (flip a) = a := by simp [flip]

def edge (i j : ι) : Prop := i ≠ j ∧ (R i j ∨ R j i)

def adjacent (a b : Sign ι) : Prop := a ≠ b ∧ ¬ edge R a.1 b.1

theorem adjacent_symm {a b : Sign ι} (h : adjacent R a b) : adjacent R b a := by
  refine ⟨h.1.symm, fun e => h.2 ?_⟩
  exact ⟨e.1.symm, e.2.symm⟩

theorem adjacent_flip (a : Sign ι) : adjacent R a (flip a) := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [adjacent, flip, edge]

variable [Fintype ι]

def near (a : Sign ι) : Finset (Sign ι) :=
  Finset.univ.filter (adjacent R a)

@[simp] theorem mem_near (a b : Sign ι) : b ∈ near R a ↔ adjacent R a b := by
  simp [near]

def reflect (a : Sign ι) : Module.End ℂ (Space ι) where
  toFun x b := if b = a then 3 * (∑ c ∈ near R a, x c) - x a else x b
  map_add' x y := by
    funext b
    by_cases h : b = a
    · simp only [h, ite_true, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · simp [h]
  map_smul' s x := by
    funext b
    by_cases h : b = a
    · simp only [h, ite_true, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    · simp [h]

theorem reflect_self (a : Sign ι) (x : Space ι) :
    reflect R a x a = 3 * (∑ c ∈ near R a, x c) - x a := by simp [reflect]

theorem reflect_other {a b : Sign ι} (h : b ≠ a) (x : Space ι) :
    reflect R a x b = x b := by simp [reflect, h]

theorem sum_reflect {a b : Sign ι} (h : ¬ adjacent R a b) (x : Space ι) :
    (∑ c ∈ near R a, reflect R b x c) = ∑ c ∈ near R a, x c := by
  apply Finset.sum_congr rfl
  intro c hc
  apply reflect_other
  rintro rfl
  exact h ((mem_near R _ _).mp hc)

theorem reflect_square (a : Sign ι) : reflect R a * reflect R a = 1 := by
  apply LinearMap.ext
  intro x
  funext b
  rw [Module.End.mul_apply, Module.End.one_apply]
  by_cases h : b = a
  · subst b
    rw [reflect_self, sum_reflect R (fun h => h.1 rfl), reflect_self, sub_sub_cancel]
  · rw [reflect_other R h, reflect_other R h]

theorem reflect_comm {a b : Sign ι} (h : edge R a.1 b.1) :
    Commute (reflect R a) (reflect R b) := by
  have hn : a ≠ b := fun e => h.1 (congrArg Prod.fst e)
  have hd : ¬ adjacent R a b := fun e => e.2 h
  apply LinearMap.ext
  intro x
  funext c
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases ha : c = a
  · subst c
    rw [reflect_self, sum_reflect R hd, reflect_other R hn, reflect_other R hn, reflect_self]
  by_cases hb : c = b
  · subst c
    rw [reflect_other R ha, reflect_self, reflect_self, sum_reflect R (fun e => hd (adjacent_symm R e)),
        reflect_other R ha]
  rw [reflect_other R ha, reflect_other R hb, reflect_other R hb, reflect_other R ha]

def action (a : Sign ι) : (Module.End ℂ (Space ι))ˣ where
  val := reflect R a * reflect R (flip a)
  inv := reflect R (flip a) * reflect R a
  val_inv := by rw [mul_assoc, ← mul_assoc (reflect R (flip a)), reflect_square, one_mul,
    reflect_square]
  inv_val := by rw [mul_assoc, ← mul_assoc (reflect R a), reflect_square, one_mul,
    reflect_square]

theorem action_flip (a : Sign ι) : action R (flip a) = (action R a)⁻¹ := by
  apply Units.ext
  change reflect R (flip a) * reflect R (flip (flip a)) = _
  rw [flip_flip]
  rfl

theorem action_comm {a b : Sign ι} (h : edge R a.1 b.1) :
    Commute (action R a) (action R b) := by
  apply Units.ext
  change Commute (reflect R a * reflect R (flip a)) (reflect R b * reflect R (flip b))
  exact ((reflect_comm R h).mul_right (reflect_comm R (a := a) (b := flip b) h)).mul_left
    ((reflect_comm R (a := flip a) (b := b) h).mul_right
      (reflect_comm R (a := flip a) (b := flip b) h))

/-- All the real parts are positive. -/
def Positive (x : Space ι) : Prop := ∀ a, 0 < (x a).re

/-- A coordinate strictly exceeding every neighbouring coordinate. -/
def Peak (x : Space ι) (a : Sign ι) : Prop :=
  ∀ b, adjacent R a b → (x b).re < (x a).re

omit [Fintype ι] in
theorem no_peak_one (a : Sign ι) : ¬ Peak R (1 : Space ι) a := by
  intro h
  exact lt_irrefl _ (h (flip a) (adjacent_flip R a))

private theorem reflect_real (x : Space ι) (a : Sign ι) :
    (reflect R a x a).re = 3 * (∑ b ∈ near R a, (x b).re) - (x a).re := by
  rw [reflect_self, Complex.sub_re, Complex.mul_re]
  norm_num [Complex.re_sum]

private theorem reflect_grows {x : Space ι} {a : Sign ι}
    (hx : Positive x) (h : ¬ Peak R x a) :
    Positive (reflect R a x) ∧ Peak R (reflect R a x) a := by
  let s : ℝ := ∑ c ∈ near R a, (x c).re
  have bound (b : Sign ι) (hb : adjacent R a b) : (x b).re ≤ s :=
    Finset.single_le_sum (f := fun c => (x c).re) (fun c _ => (hx c).le)
      ((mem_near R a b).mpr hb)
  unfold Peak at h
  push Not at h
  obtain ⟨b, hb, hba⟩ := h
  have ha : (x a).re ≤ s := hba.trans (bound b hb)
  have hs : 0 < s := (hx a).trans_le ha
  have hh : s < (reflect R a x a).re := by
    rw [reflect_real]
    change s < 3 * s - (x a).re
    linarith
  constructor
  · intro c
    by_cases he : c = a
    · subst c
      exact hs.trans hh
    rw [reflect_other R he]
    exact hx c
  · intro c hc
    rw [reflect_other R hc.1.symm]
    exact (bound c hc).trans_lt hh

private theorem reflect_peak {x : Space ι} {a b : Sign ι}
    (ha : Peak R (reflect R a x) a) (hb : Peak R (reflect R a x) b) (hne : b ≠ a) :
    edge R a.1 b.1 ∧ Peak R x b := by
  have h : ¬ adjacent R a b := fun e =>
    (lt_asymm (ha b e) (hb a (adjacent_symm R e)))
  refine ⟨Classical.byContradiction fun e => h ⟨hne.symm, e⟩, ?_⟩
  intro c hc
  have hca : c ≠ a := by
    rintro rfl
    exact h (adjacent_symm R hc)
  simpa only [reflect_other R hca, reflect_other R hne] using hb c hc

/-- A letter either cancels an exposed inverse or creates a peak.
All other peaks commute with the letter and were already exposed. -/
theorem action_step {x : Space ι} {a : Sign ι}
    (hx : Positive x) (h : ¬ Peak R x (flip a)) :
    Positive ((action R a).val x) ∧ Peak R ((action R a).val x) a ∧
    ∀ b : Sign ι, Peak R ((action R a).val x) b →
      b = a ∨ (edge R a.1 b.1 ∧ Peak R x b) := by
  obtain ⟨hp, hf⟩ := reflect_grows R hx h
  have hn : ¬ Peak R (reflect R (flip a) x) a := fun h' =>
    lt_asymm (h' (flip a) (adjacent_flip R a)) (hf a (adjacent_symm R (adjacent_flip R a)))
  obtain ⟨hq, ha⟩ := reflect_grows R hp hn
  refine ⟨hq, ha, ?_⟩
  intro b hb
  by_cases he : b = a
  · exact Or.inl he
  obtain ⟨e, hb'⟩ := reflect_peak R ha hb he
  have hne : b ≠ flip a := fun heq => e.1 (congrArg Prod.fst heq.symm : (flip a).1 = b.1)
  exact Or.inr ⟨e, (reflect_peak R hf hb' hne).2⟩

end K516.Graph


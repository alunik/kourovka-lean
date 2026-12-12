import K2046.TreeSeed

noncomputable section
namespace K2046

lemma step_up {x : V} {i : C} (h : x.1.head? ≠ some i) :
    (step x i).1 = i :: x.1 := by
  simp [step, h]

lemma step_down {x : V} {i : C} (h : x.1.head? = some i) :
    x.1 = i :: (step x i).1 := by
  obtain ⟨_ | ⟨j, l⟩, hx⟩ := x
  · simp at h
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst j
    simp [step]

lemma step_cases (x : V) (i : C) :
    (step x i).1 = i :: x.1 ∨ x.1 = i :: (step x i).1 := by
  by_cases h : x.1.head? = some i
  · exact .inr (step_down h)
  · exact .inl (step_up h)

lemma depth_step {x : V} {i : C} :
    (step x i).1.length = x.1.length + 1 ∨
    (step x i).1.length + 1 = x.1.length := by
  rcases step_cases x i with e|e
  · exact .inl (by rw [e, List.length_cons])
  · exact .inr (by simpa only [List.length_cons] using congrArg List.length e.symm)

lemma depth_step_down {x : V} {i : C} :
    (step x i).1.length + 1 = x.1.length ↔ x.1.head? = some i := by
  by_cases h : x.1.head? = some i
  · exact iff_of_true (by simpa only [List.length_cons] using congrArg List.length (step_down h).symm) h
  · simp [step_up h, h]
    omega

@[simp] theorem step_step (x : V) (i : C) : step (step x i) i = x := by
  apply Subtype.ext
  obtain ⟨_ | ⟨j, l⟩, hx⟩ := x
  · simp [step]
  · by_cases h : j = i
    · subst j
      have hn : l.head? ≠ some i := by
        cases l with
        | nil => simp
        | cons k t => exact fun e => (List.isChain_cons_cons.mp hx).1 (Option.some.inj e).symm
      simp [step, hn]
    · simp [step, h]

theorem step_injective (x : V) : Function.Injective (step x) := by
  intro i j e
  by_cases h : x.1.head? = some i
  · have d := (depth_step_down.mpr h)
    rw [e, depth_step_down] at d
    exact Option.some.inj (h.symm.trans d)
  · have h' : x.1.head? ≠ some j := by
      intro f
      have d := depth_step_down.mpr f
      rw [← e, depth_step_down] at d
      exact h d
    have d := congrArg Subtype.val e
    rw [step_up h, step_up h'] at d
    exact (List.cons.inj d).1

theorem step_ne (x : V) (i : C) : step x i ≠ x := by
  intro h
  have d := depth_step (x := x) (i := i)
  rw [h] at d
  omega

theorem root_induct {P : V → Prop} (hr : P root)
    (hs : ∀ x i, (step x i).1 = i :: x.1 → P x → P (step x i)) (x : V) : P x := by
  obtain ⟨l, hl⟩ := x
  induction l with
  | nil => exact hr
  | cons i l ih =>
    let y : V := ⟨l, hl.tail⟩
    have hn : y.1.head? ≠ some i := by
      change l.head? ≠ some i
      cases l with
      | nil => simp
      | cons j t => exact fun e => (List.isChain_cons_cons.mp hl).1 (Option.some.inj e).symm
    have z := hs y i (step_up hn) (ih hl.tail)
    have he : step y i = ⟨i :: l, hl⟩ := Subtype.ext (step_up hn)
    exact he ▸ z

theorem reached {P : V → Prop} (a : V) (ha : P a)
    (hs : ∀ x i, P x → P (step x i)) (x : V) : P x := by
  have back : P a → P root := by
    refine root_induct (P := fun y => P y → P root) id ?_ a
    intro y i _ hy h
    exact hy (by simpa using hs (step y i) i h)
  exact root_induct (back ha) (fun y i _ => hs y i) x

private theorem color_exists (g : L) (x : V) (i : C) :
    ∃ j, step (g.1 x) j = g.1 (step x i) :=
  (g.2 x (step x i)).mp ⟨i, rfl⟩

private def colorFn (g : L) (x : V) (i : C) : C := (color_exists g x i).choose

private theorem color_spec (g : L) (x : V) (i : C) :
    step (g.1 x) (colorFn g x i) = g.1 (step x i) :=
  (color_exists g x i).choose_spec

def localPerm (g : L) (x : V) : Equiv.Perm C :=
  Equiv.ofBijective (colorFn g x) (Finite.injective_iff_bijective.mp (by
    intro i j h
    apply step_injective x
    apply g.1.injective
    rw [← color_spec, ← color_spec, h]))

theorem map_step (g : L) (x : V) (i : C) :
    g.1 (step x i) = step (g.1 x) (localPerm g x i) := (color_spec g x i).symm

theorem localPerm_step_self (g : L) (x : V) (i : C) :
    localPerm g (step x i) i = localPerm g x i := by
  apply step_injective (g.1 (step x i))
  rw [← map_step, step_step, map_step, step_step]

@[simp] theorem localPerm_one (x : V) : localPerm 1 x = 1 := by
  apply Equiv.ext
  intro i
  exact step_injective x (map_step 1 x i).symm

theorem localPerm_mul (g h : L) (x : V) :
    localPerm (g * h) x = localPerm g (h.1 x) * localPerm h x := by
  apply Equiv.ext
  intro i
  apply step_injective ((g * h).1 x)
  rw [← map_step]
  change g.1 (h.1 (step x i)) = step (g.1 (h.1 x)) (localPerm g _ (localPerm h x i))
  rw [map_step h, map_step g]

theorem localPerm_inv (g : L) (x : V) :
    localPerm g⁻¹ x = (localPerm g (g⁻¹.1 x))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← localPerm_mul, mul_inv_cancel, localPerm_one]

def W : Subgroup L where
  carrier := {g | ∀ x, localPerm g x = 1}
  one_mem' := localPerm_one
  mul_mem' := by
    intro g h hg hh x
    change ∀ x, localPerm g x = 1 at hg
    change ∀ x, localPerm h x = 1 at hh
    rw [localPerm_mul, hg, hh, one_mul]
  inv_mem' := by
    intro g hg x
    change ∀ x, localPerm g x = 1 at hg
    rw [localPerm_inv, hg, inv_one]

@[simp] lemma mem_W (g : L) : g ∈ W ↔ ∀ x, localPerm g x = 1 := Iff.rfl

lemma W_step {g : L} (h : g ∈ W) (x : V) (i : C) :
    g.1 (step x i) = step (g.1 x) i := by
  simpa only [(mem_W g).mp h, Equiv.Perm.one_apply] using map_step g x i

lemma W_ext_at {g h : L} (hg : g ∈ W) (hh : h ∈ W) (x : V) (eq : g.1 x = h.1 x) :
    g = h := by
  apply Subtype.ext
  apply Equiv.ext
  refine reached (P := fun y => g.1 y = h.1 y) x eq ?_
  intro y i he
  rw [W_step hg, W_step hh, he]

lemma W_ext {g h : L} (hg : g ∈ W) (hh : h ∈ W) (eq : g.1 root = h.1 root) :
    g = h := W_ext_at hg hh root eq

end K2046

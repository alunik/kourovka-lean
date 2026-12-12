import K2046.TreeBasic

/-! # End space

A direction at every vertex points towards an end exactly when each edge is
oriented by exactly one of its two incident vertices. -/

noncomputable section
open Set Filter Topology
namespace K2046

abbrev Y := {f : V → C // ∀ x : V, ∀ i : C, f (step x i) = i ↔ f x ≠ i}

instance : CompactSpace Y := by
  have hc : IsClosed {f : V → C | ∀ x : V, ∀ i : C, f (step x i) = i ↔ f x ≠ i} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun i => ?_
    let T : Set (C × C) := {p | p.1 = i ↔ p.2 ≠ i}
    let e : (V → C) → C × C := fun f => (f (step x i), f x)
    have he : Continuous e := (continuous_apply (step x i)).prodMk (continuous_apply x)
    change IsClosed (e ⁻¹' T)
    exact (isClosed_discrete T).preimage he
  exact isCompact_iff_compactSpace.mp hc.isCompact

private def initialDir : List C → C
  | [] => 0
  | i :: l => if initialDir l = i then (if i = 0 then 1 else 0) else i

private lemma initialDir_cons (i : C) (l : List C) :
    initialDir (i :: l) = i ↔ initialDir l ≠ i := by
  by_cases h : initialDir l = i
  · by_cases hi : i = 0
    · simp [initialDir, h, hi]
    · simp [initialDir, h, hi, Ne.symm hi]
  · simp [initialDir, h]

instance : Nonempty Y := by
  refine ⟨⟨fun x => initialDir x.1, ?_⟩⟩
  intro x i
  dsimp only
  unfold step
  split
  · rename_i h
    change initialDir x.1.tail = i ↔ initialDir x.1 ≠ i
    obtain ⟨_ | ⟨j, l⟩, hx⟩ := x
    · simp at h
    · simp only [List.head?_cons, Option.some.injEq] at h
      subst j
      simp [initialDir_cons]
  · exact initialDir_cons i x.1

def cone (x : V) (i : C) : Set Y := {y | y.1 x = i}

@[simp] theorem mem_cone (y : Y) (x : V) (i : C) : y ∈ cone x i ↔ y.1 x = i := Iff.rfl

theorem cone_clopen (x : V) (i : C) : IsClopen (cone x i) := by
  have h : Continuous (fun y : Y => y.1 x) := (continuous_apply x).comp continuous_subtype_val
  exact (isClopen_discrete ({i} : Set C)).preimage h

theorem cone_step (x : V) (i : C) : cone (step x i) i = (cone x i)ᶜ := by
  ext y
  exact y.2 x i

theorem cone_refine (x : V) {i j : C} (hne : j ≠ i) : cone (step x i) j ⊆ cone x i := by
  intro y hy
  by_contra h
  exact hne ((mem_cone y _ _ |>.mp hy).symm.trans ((y.2 x i).mpr h))

/-! # Forward rays and the cone neighbourhood basis -/

def ray (y : Y) (x : V) : ℕ → V
  | 0 => x
  | n + 1 => step (ray y x n) (y.1 (ray y x n))

@[simp] theorem ray_zero (y : Y) (x : V) : ray y x 0 = x := rfl
theorem ray_succ (y : Y) (x : V) (n : ℕ) :
    ray y x (n+1) = step (ray y x n) (y.1 (ray y x n)) := rfl

theorem ray_one (y : Y) (x : V) : ray y x 1 = step x (y.1 x) := rfl

theorem ray_add (y : Y) (x : V) (m n : ℕ) :
    ray y x (m+n) = ray y (ray y x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, ray_succ, ih, ray_succ y (ray y x m)]

theorem ray_forward (y : Y) (x : V) : y.1 (step x (y.1 x)) ≠ y.1 x :=
  fun h => (y.2 x (y.1 x)).mp h rfl

theorem ray_length (y : Y) (n : ℕ) : (ray y root n).1.length = n := by
  have aux : ∀ k, (ray y root k).1.length = k ∧
      (ray y root k).1.head? ≠ some (y.1 (ray y root k)) := by
    intro k
    induction k with
    | zero => simp [root, ray]
    | succ k ih =>
      let v := ray y root k
      have h : v.1.head? ≠ some (y.1 v) := ih.2
      change (step v (y.1 v)).1.length = k + 1 ∧
        (step v (y.1 v)).1.head? ≠ some (y.1 (step v (y.1 v)))
      rw [step_up h, List.length_cons, List.head?_cons]
      exact ⟨congrArg Nat.succ ih.1, fun e => ray_forward y v (Option.some.inj e.symm)⟩
  exact (aux n).1

/-- Every forward ray joins the one based at the root. -/
theorem ray_meet (y : Y) (x : V) : ∃ a b : ℕ, ray y x a = ray y root b := by
  refine reached (P := fun v => ∃ a b : ℕ, ray y v a = ray y root b) root ⟨0,0,rfl⟩ ?_ x
  rintro v i ⟨a,b,h⟩
  by_cases hi : y.1 v = i
  · subst i
    cases a with
    | zero =>
      change v = ray y root b at h
      exact ⟨0,b+1, by rw [ray_zero, ray_succ y root, ← h]⟩
    | succ a =>
      refine ⟨a,b,?_⟩
      rw [← h, Nat.add_comm a, ray_add, ray_one]
  · refine ⟨1+a,b,?_⟩
    rw [ray_add, ray_one, (y.2 v i).mpr hi, step_step, h]

def rayCone (y : Y) (x : V) (n : ℕ) : Set Y :=
  cone (ray y x n) (y.1 (ray y x n))

theorem rayCone_antitone (y : Y) (x : V) : Antitone (rayCone y x) :=
  antitone_nat_of_succ_le fun n => cone_refine (ray y x n) (ray_forward y (ray y x n))

theorem rayCone_eventually (y : Y) (x : V) :
    ∀ᶠ n in atTop, rayCone y root n ⊆ cone x (y.1 x) := by
  obtain ⟨m,n,h⟩ := ray_meet y x
  filter_upwards [eventually_ge_atTop n] with k hk
  refine (rayCone_antitone y root hk).trans ?_
  have hn : rayCone y root n = rayCone y x m := by unfold rayCone; rw [h]
  rw [hn]
  exact rayCone_antitone y x (Nat.zero_le m)

theorem rayCone_ext {z y : Y} (h : ∀ n, z ∈ rayCone y root n) : z = y := by
  apply Subtype.ext
  funext x
  obtain ⟨n, hn⟩ := (rayCone_eventually y x).exists
  exact hn (h n)

theorem rayCone_basis {y : Y} {s : Set Y} (hs : s ∈ 𝓝 y) :
    ∃ n, rayCone y root n ⊆ s := by
  by_contra hn
  have hex : ∀ n, ∃ z ∈ rayCone y root n, z ∉ s :=
    fun n => Set.not_subset.mp (fun he => hn ⟨n, he⟩)
  choose z hz hnot using hex
  have ht : Tendsto z atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    exact tendsto_nhds_of_eventually_eq ((rayCone_eventually y x).mono fun n h => h (hz n))
  obtain ⟨n, hn⟩ := (ht.eventually (show ∀ᶠ a in 𝓝 y, a ∈ s from hs)).exists
  exact hnot n hn

/-! # Automorphisms act continuously on ends -/

private def moveDir (g : L) (y : Y) (x : V) :=
  localPerm g (g.1.symm x) (y.1 (g.1.symm x))

private theorem moveDir_apply (g : L) (y : Y) (x : V) :
    moveDir g y (g.1 x) = localPerm g x (y.1 x) := by simp [moveDir]

private def moveEnd (g : L) (y : Y) : Y := by
  refine ⟨moveDir g y, ?_⟩
  intro u j
  obtain ⟨x, rfl⟩ := g.1.surjective u
  obtain ⟨i, rfl⟩ := (localPerm g x).surjective j
  rw [← map_step, moveDir_apply, moveDir_apply, ← localPerm_step_self g x i]
  -- The local permutations agree on the traversed edge.
  rw [Equiv.apply_eq_iff_eq, y.2 x i, localPerm_step_self]
  exact (not_congr (localPerm g x).injective.eq_iff).symm

instance : MulAction L Y where
  smul := moveEnd
  one_smul := by
    intro y
    apply Subtype.ext
    funext x
    change moveDir 1 y ((1 : L).1 x) = y.1 x
    rw [moveDir_apply, localPerm_one]
    rfl
  mul_smul := by
    intro g h y
    apply Subtype.ext
    funext u
    obtain ⟨x,rfl⟩ := (g*h).1.surjective u
    change moveDir (g*h) y ((g*h).1 x) = moveDir g (moveEnd h y) (g.1 (h.1 x))
    rw [moveDir_apply, localPerm_mul, moveDir_apply]
    change localPerm g (h.1 x) (localPerm h x (y.1 x)) =
      localPerm g (h.1 x) (moveDir h y (h.1 x))
    rw [moveDir_apply]

theorem end_apply (g : L) (y : Y) (x : V) :
    (g • y).1 (g.1 x) = localPerm g x (y.1 x) :=
  moveDir_apply g y x

theorem smul_mem_cone (g : L) (y : Y) (x : V) (i : C) :
    g • y ∈ cone (g.1 x) (localPerm g x i) ↔ y ∈ cone x i := by
  rw [mem_cone, end_apply, mem_cone]
  exact (localPerm g x).injective.eq_iff

theorem end_ray (g : L) (y : Y) (x : V) (n : ℕ) :
    g.1 (ray y x n) = ray (g • y) (g.1 x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ray_succ, map_step, ← end_apply, ih, ray_succ]

theorem direction_continuous (x : V) : Continuous (fun y : Y => y.1 x) :=
  (continuous_apply x).comp continuous_subtype_val

private theorem eventually_vertex (p : L × Y) (x : V) :
    ∀ᶠ q : L × Y in 𝓝 p, q.1.1 x = p.1.1 x :=
  ((continuous_vertex x).comp (continuous_fst (X := L) (Y := Y))).continuousAt
    ((isOpen_discrete ({p.1.1 x} : Set V)).mem_nhds rfl)

instance : ContinuousSMul L Y where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro u
    obtain ⟨x,rfl⟩ := p.1.1.surjective u
    apply tendsto_nhds_of_eventually_eq
    have ev : ∀ᶠ q : L × Y in 𝓝 p, q.2.1 x = p.2.1 x :=
      ((direction_continuous x).comp (continuous_snd (X := L) (Y := Y))).continuousAt
        ((isOpen_discrete ({p.2.1 x} : Set C)).mem_nhds rfl)
    filter_upwards [eventually_vertex p x, eventually_vertex p (step x (p.2.1 x)), ev]
      with q h h' hy
    change (q.1 • q.2).1 (p.1.1 x) = (p.1 • p.2).1 (p.1.1 x)
    rw [end_apply p.1, ← h, end_apply, hy]
    apply step_injective (q.1.1 x)
    rw [← map_step, h, ← map_step, h']

end K2046

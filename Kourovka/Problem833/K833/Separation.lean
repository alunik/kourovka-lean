import K833.Basic

/-! A cut between adjacent values turns a small displacement into an exact symmetry. -/
set_option autoImplicit false

namespace K833

universe u
variable {G : Type u} [Group G]

/-- Right translations preserving a subset. -/
def preserving (P : G → Prop) : Subgroup G where
  carrier := {g | ∀ x, P (x * g) ↔ P x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [← mul_assoc]
    exact (hh (x * g)).trans (hg x)
  inv_mem' := by
    intro g hg x
    have e := hg (x * g⁻¹)
    rw [inv_mul_cancel_right] at e
    exact e.symm

omit [Group G] in
theorem below_cut {f : G → ℝ} (hf : Scaled f) {x : G} {j : ℕ}
    (h : f x < level j) : f x ≤ level (j + 1) := by
  rcases hf x with h0 | ⟨k, hk⟩
  · rw [h0]
    exact (level_pos _).le
  · rw [hk] at h ⊢
    exact level_strict.antitone (Nat.succ_le_of_lt (level_strict.lt_iff_gt.mp h))

theorem return_cut {f : G → ℝ} (hf : Scaled f) {g : G} {j : ℕ}
    (h : ∀ x : G, |f (x * g) - f x| < level j - level (j + 1)) :
    g ∈ preserving (fun x => level j ≤ f x) := by
  intro x
  have hx := abs_lt.mp (h x)
  constructor
  · intro h1
    by_contra! h2
    have := below_cut hf h2
    linarith
  · intro h1
    by_contra! h2
    have := below_cut hf h2
    linarith

/-- Every admissible zero set contains the full intersection. -/
theorem forced_zero {a b : G} {f : G → ℝ} (hf : Scaled f)
    (h1 : f 1 = 0) (hb : ∀ x : G, f (x * b) = f x) (hr : Returns a f)
    {z : G} (hz : z ∈ meet a b) : f z = 0 := by
  rcases hf z with h | ⟨j, hj⟩
  · exact h
  obtain ⟨d, hd, hd'⟩ := hr (level j - level (j + 1))
    (sub_pos.mpr (level_strict (Nat.lt_succ_self _)))
  let K := preserving (fun x : G => level j ≤ f x)
  have ha : a ^ d ∈ K := return_cut hf hd'
  have hbk : b ∈ K := by
    intro x
    simp only [hb]
  have hs : stage a b (d - 1) ≤ K := by
    unfold stage
    rw [Nat.sub_add_cancel hd]
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ha
    · exact hbk
  have hz' : ∀ x : G, level j ≤ f (x * z) ↔ level j ≤ f x :=
    hs ((iInf_le (stage a b) (d - 1) : meet a b ≤ _) hz)
  have hle := (hz' 1).mp (by rw [one_mul, hj])
  rw [h1] at hle
  exact ((level_pos j).not_ge hle).elim

end K833

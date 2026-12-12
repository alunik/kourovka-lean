import K833.Basic

/-! Coding the first failed membership test by a single real number. -/
set_option autoImplicit false

namespace K833
universe u

variable {G : Type u} [Group G]

/-- An existential form keeps the least-index choice out of subsequent arguments. -/
def Encodes (a b x : G) (r : ℝ) : Prop :=
  (r = 0 ∧ x ∈ meet a b) ∨
  ∃ j : ℕ, r = level j ∧ x ∉ stage a b j ∧ ∀ i < j, x ∈ stage a b i

theorem encode_exists (a b x : G) : ∃ r, Encodes a b x r := by
  classical
  by_cases h : ∃ n : ℕ, x ∉ stage a b n
  · refine ⟨level (Nat.find h), Or.inr ⟨Nat.find h, rfl, Nat.find_spec h, ?_⟩⟩
    intro i hi
    exact not_not.mp (Nat.find_min h hi)
  · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
    exact Subgroup.mem_iInf.mpr (fun i => Classical.byContradiction fun hn => h ⟨i, hn⟩)

variable {a b x y : G} {r s : ℝ}

theorem Encodes.nonneg (h : Encodes a b x r) : 0 ≤ r := by
  rcases h with ⟨rfl, _⟩ | ⟨i, rfl, _⟩
  · exact le_rfl
  · exact (level_pos i).le

theorem Encodes.zero (h : Encodes a b x r) : r = 0 ↔ x ∈ meet a b := by
  rcases h with ⟨rfl, hx⟩ | ⟨i, rfl, hi, _⟩
  · exact iff_of_true rfl hx
  · exact iff_of_false (level_pos i).ne' (fun hx => hi (Subgroup.mem_iInf.mp hx i))

theorem Encodes.large (h : Encodes a b x r) (h' : Encodes a b y s)
    {N : ℕ} (he : ∀ j < N, x ∈ stage a b j ↔ y ∈ stage a b j)
    (hr : level N < r) : r = s := by
  rcases h with ⟨rfl, _⟩ | ⟨i, rfl, hi, hprev⟩
  · exact ((level_pos N).not_ge hr.le).elim
  have hin : i < N := level_strict.lt_iff_gt.mp hr
  have hy : y ∉ stage a b i := fun h => hi ((he i hin).mpr h)
  rcases h' with ⟨rfl, hall⟩ | ⟨j, rfl, hj, hprev'⟩
  · exact (hy (Subgroup.mem_iInf.mp hall i)).elim
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (hy (hprev' i hlt)).elim
  · rw [heq]
  · exact (hj ((he j (hgt.trans hin)).mp (hprev j hgt))).elim

theorem Encodes.near (h : Encodes a b x r) (h' : Encodes a b y s)
    {N : ℕ} (he : ∀ j < N, x ∈ stage a b j ↔ y ∈ stage a b j) :
    |r - s| ≤ level N := by
  by_cases heq : r = s
  · rw [heq, sub_self, abs_zero]
    exact (level_pos N).le
  have hr : r ≤ level N := le_of_not_gt (fun ht => heq (h.large h' he ht))
  have hs : s ≤ level N :=
    le_of_not_gt (fun ht => heq (h'.large h (fun j hj => (he j hj).symm) ht).symm)
  have hr0 := h.nonneg
  have := h'.nonneg
  exact abs_le.mpr (by constructor <;> linarith)

theorem translate_mem (H : Subgroup G) {g : G} (h : g ∈ H) (x : G) :
    x * g ∈ H ↔ x ∈ H := by
  constructor
  · intro he
    simpa using H.mul_mem he (H.inv_mem h)
  · exact fun hx => H.mul_mem hx h

theorem attain (a b : G) :
    ∃ f : G → ℝ, Scaled f ∧ (∀ x, f x = 0 ↔ x ∈ meet a b) ∧
      (∀ x, f (x * b) = f x) ∧ FiniteApprox a f := by
  choose f hf using encode_exists a b
  refine ⟨f, ?_, fun x => (hf x).zero, ?_, ?_⟩
  · intro x
    rcases hf x with ⟨h, _⟩ | ⟨i, h, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, h⟩
  · intro x
    by_contra hn
    obtain ⟨N, hN⟩ := level_small (abs_pos.mpr (sub_ne_zero.mpr hn))
    apply hN.not_ge
    apply (hf (x * b)).near (hf x)
    intro j _
    apply translate_mem
    exact Subgroup.subset_closure (by simp)
  · intro ε hε
    obtain ⟨N, hN⟩ := level_small hε
    refine ⟨N.factorial, Nat.factorial_pos _, fun k =>
      ⟨k % N.factorial, Nat.mod_lt k (Nat.factorial_pos _), fun x => ?_⟩⟩
    refine lt_of_le_of_lt ((hf _).near (hf _) ?_) hN
    intro j hj
    have hd : j + 1 ∣ N.factorial := Nat.dvd_factorial (Nat.succ_pos _) hj
    have ha : a ^ (j + 1) ∈ stage a b j := Subgroup.subset_closure (by simp)
    have hm : a ^ N.factorial ∈ stage a b j := by
      obtain ⟨d, he⟩ := hd
      rw [he, pow_mul]
      exact (stage a b j).pow_mem ha _
    have hg := (stage a b j).pow_mem hm (k / N.factorial)
    have hmul : x * a ^ k =
        x * a ^ (k % N.factorial) * (a ^ N.factorial) ^ (k / N.factorial) := by
      rw [mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hmul]
    exact translate_mem _ hg _

end K833

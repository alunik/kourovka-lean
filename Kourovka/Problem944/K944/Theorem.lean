import Mathlib

/-!
# V. M. Poletskikh, Kourovka 9.44

A finite product-set characterization of layer compactness.
The argument works in every Hausdorff topological group.
-/

set_option autoImplicit false
open Set
open scoped Pointwise
universe u
namespace K944
section

variable {G : Type*} [Group G]

/-- Right quotients of distinct entries avoid the prescribed set. -/
private def Sep (K : Set G) (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a * b⁻¹ ∉ K

private def Growth (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ K : Set G, IsCompact K →
    ∃ L : Set G, IsCompact L ∧ ∀ A : Finset G, A.card = r → 1 ∈ A → Sep L A →
      ∃ B : Finset G, B.card = r + 1 ∧
        (∀ b ∈ B, ∃ x ∈ A, ∃ y ∈ A, b = x * y) ∧ Sep K B

/-- More points than right translates force a short right quotient. -/
private lemma collision {ι : Type*} [Fintype ι] {A : Finset G} {E : Set G}
    {f : ι → G} (hc : A.card < Fintype.card ι)
    (h : ∀ i, ∃ a ∈ A, f i * a⁻¹ ∈ E) :
    ∃ i j, i ≠ j ∧ f i * (f j)⁻¹ ∈ E * E⁻¹ := by
  classical
  choose a ha he using h
  obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨a i, ha i⟩ : ↥A)) (by simpa using hc)
  have eq : a i = a j := congrArg Subtype.val e
  refine ⟨i, j, hij, Set.mem_mul.mpr ⟨_, he i, (f j * (a j)⁻¹)⁻¹, ?_, ?_⟩⟩
  · simpa only [Set.mem_inv, inv_inv] using he j
  · rw [eq, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right]

/-- A finite approximate orbit starting at the identity produces a bounded power. -/
private lemma small_power {A : Finset G} {K : Set G} {x : G} {r : ℕ}
    (hk : 1 ∈ K) (hc : A.card = r) (ho : 1 ∈ A)
    (h : ∀ a ∈ A, ∃ b ∈ A, a * x * b⁻¹ ∈ K) :
    ∃ n ∈ Set.Icc 1 r, x ^ n ∈ K ^ r * (K ^ r)⁻¹ := by
  have walk (i : ℕ) : ∃ a ∈ A, x ^ i * a⁻¹ ∈ K ^ i := by
    induction i with
    | zero => exact ⟨1, ho, by simp⟩
    | succ i ih =>
      obtain ⟨a, ha, ei⟩ := ih
      obtain ⟨b, hb, eb⟩ := h a ha
      refine ⟨b, hb, ?_⟩
      rw [pow_succ, pow_succ]
      exact Set.mem_mul.mpr ⟨_, ei, _, eb, by simp only [← mul_assoc, inv_mul_cancel_right]⟩
  have near (i : Fin (r + 1)) : ∃ a ∈ A, x ^ (i : ℕ) * a⁻¹ ∈ K ^ r := by
    obtain ⟨a, ha, e⟩ := walk i
    exact ⟨a, ha, Set.pow_subset_pow_right hk (Nat.le_of_lt_succ i.isLt) e⟩
  obtain ⟨i, j, hij, e⟩ := collision (f := fun i : Fin (r + 1) => x ^ (i : ℕ))
    (by simp [hc]) near
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j.val - i.val, Set.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [pow_sub x (le_of_lt hlt : i.val ≤ j.val)]
    have e' : (x ^ i.val * (x ^ j.val)⁻¹)⁻¹ ∈ (K ^ r * (K ^ r)⁻¹)⁻¹ :=
      Set.mem_inv.mpr (by rw [inv_inv]; exact e)
    simpa only [mul_inv_rev, inv_inv] using e'
  · refine ⟨i.val - j.val, Set.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [pow_sub x (le_of_lt hgt : j.val ≤ i.val)]
    exact e

/-- Add a new product by translating one endpoint. -/
private lemma expand {A : Finset G} {K : Set G} {x : G}
    (ha : 1 ∈ A) (hx : x ∈ A) (hA : Sep K A)
    (h : ∃ a ∈ A, ∀ b ∈ A, a * x * b⁻¹ ∉ (insert 1 (K ∪ K⁻¹) : Set G)) :
    ∃ B : Finset G, B.card = A.card + 1 ∧
      (∀ b ∈ B, ∃ u ∈ A, ∃ v ∈ A, b = u * v) ∧ Sep K B := by
  classical
  obtain ⟨a, mem, far⟩ := h
  have fresh : a * x ∉ A := fun hin => far _ hin (by simp)
  refine ⟨insert (a * x) A, Finset.card_insert_of_notMem fresh, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨a, mem, x, hx, rfl⟩
    · exact ⟨b, hb, 1, ha, (mul_one b).symm⟩
  · intro b hb c hc hne hnear
    rcases Finset.mem_insert.mp hb with rfl | hb <;>
      rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hne rfl
    · exact far c hc (Or.inr (Or.inl hnear))
    · apply far b hb
      exact Or.inr (Or.inr (Set.mem_inv.mpr (by simpa only [mul_inv_rev, inv_inv] using hnear)))
    · exact hA b hb c hc hne hnear

variable [TopologicalSpace G] [IsTopologicalGroup G]

private lemma growth_of_layers
    (layers : ∀ n : ℕ, 0 < n → ∀ C : Set G, IsCompact C →
      IsCompact ((fun x : G => x ^ n) ⁻¹' C)) : Growth G := by
  intro r hr K hK
  let P : Set G := insert 1 (K ∪ K⁻¹)
  have hp : IsCompact P := (hK.union hK.inv).insert 1
  have hpr : IsCompact (P ^ r) := by
    clear hr
    induction r with
    | zero => rw [pow_zero]; exact (isCompact_singleton (x := (1 : G)))
    | succ n ih => rw [pow_succ]; exact ih.mul hp
  let U := ⋃ j ∈ Set.Icc 1 r, (fun t : G => t ^ j) ⁻¹' (P ^ r * (P ^ r)⁻¹)
  have hu : IsCompact U :=
    (Set.finite_Icc 1 r).isCompact_biUnion fun j hj =>
      layers j hj.1 _ (hpr.mul hpr.inv)
  refine ⟨K ∪ U, hK.union hu, ?_⟩
  intro A hc ho hs
  obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) 1
  have hxu : x ∉ U := by
    intro he
    exact hs x hx 1 ho hne (Or.inr (by simpa using he))
  have far : ∃ a ∈ A, ∀ b ∈ A, a * x * b⁻¹ ∉ P := by
    by_contra! h
    obtain ⟨j, hj, he⟩ := small_power (Set.mem_insert _ _) hc ho h
    exact hxu (Set.mem_iUnion₂.mpr ⟨j, hj, he⟩)
  rw [← hc]
  exact expand ho hx (fun a ha b hb ne e => hs a ha b hb ne (Or.inl e)) far

/- The powers of a prospective counterexample form a separated finite set.
Products of its members are covered by right translates indexed by that same set. -/
omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma wrap {n : ℕ} (hn : 0 < n) {x : G} {L E : Set G} (he : 1 ∈ E)
    (hxn : x ^ n ∈ E)
    (hx : ∀ j ∈ Set.Ico 1 n, x ^ j ∉ (insert 1 (L ∪ L⁻¹) : Set G)) :
    ∃ A : Finset G, A.card = n ∧ 1 ∈ A ∧ Sep L A ∧
      ∀ u ∈ A, ∀ v ∈ A, ∃ a ∈ A, u * v * a⁻¹ ∈ E := by
  classical
  have avoid (i j : ℕ) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
      x ^ i * (x ^ j)⁻¹ ∉ (insert 1 (L ∪ L⁻¹) : Set G) := by
    rcases lt_or_gt_of_ne ne with h | h
    · have hbad := hx (j-i) (Set.mem_Ico.mpr ⟨by omega, by omega⟩)
      rw [pow_sub x h.le] at hbad
      intro e
      have einv : (x ^ i * (x ^ j)⁻¹)⁻¹ ∈ (insert 1 (L ∪ L⁻¹) : Set G) := by
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_inv, inv_inv, inv_eq_one] at e ⊢
        tauto
      apply hbad
      simpa only [mul_inv_rev, inv_inv] using einv
    · rw [← pow_sub x h.le]
      exact hx _ (Set.mem_Ico.mpr ⟨by omega, by omega⟩)
  let A := (Finset.range n).image (fun j => x ^ j)
  have mem (i : ℕ) (hi : i < n) : x ^ i ∈ A :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have rep (u : G) (hu : u ∈ A) : ∃ i < n, x ^ i = u := by
    simpa only [A, Finset.mem_image, Finset.mem_range] using hu
  refine ⟨A, ?_, by simpa using mem 0 hn, ?_, ?_⟩
  · apply (Finset.card_image_of_injOn ?_).trans (Finset.card_range n)
    intro i hi j hj eq
    by_contra hne
    change x ^ i = x ^ j at eq
    exact avoid i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne (by simp [eq])
  · intro u hu v hv hne bad
    obtain ⟨i, hi, rfl⟩ := rep u hu
    obtain ⟨j, hj, rfl⟩ := rep v hv
    exact avoid i j hi hj (fun e => hne (by rw [e])) (Or.inr (Or.inl bad))
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := rep u hu
    obtain ⟨j, hj, rfl⟩ := rep v hv
    rw [← pow_add]
    by_cases h : i + j < n
    · exact ⟨_, mem _ h, by simpa using he⟩
    · refine ⟨_, mem (i + j - n) (by omega), ?_⟩
      have e : x ^ (i + j) = x ^ n * x ^ (i + j - n) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : n ≤ i + j)]
      rw [e, mul_inv_cancel_right]
      exact hxn

private lemma layers_of_growth [T2Space G] (growth : Growth G) :
    ∀ n : ℕ, 0 < n → ∀ C : Set G, IsCompact C →
      IsCompact ((fun x : G => x ^ n) ⁻¹' C) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn C hC
    by_cases h : n = 1
    · subst n
      simpa using hC
    let E := insert 1 C
    have he : IsCompact E := hC.insert 1
    obtain ⟨L, hl, expandSet⟩ := growth n (by omega) (E * E⁻¹) (he.mul he.inv)
    let D := insert 1 (L ∪ L⁻¹)
    have hd : IsCompact D := (hl.union hl.inv).insert 1
    have hu : IsCompact (⋃ j ∈ Set.Ico 1 n, (fun t : G => t ^ j) ⁻¹' D) :=
      (Set.finite_Ico 1 n).isCompact_biUnion fun j hj => ih j hj.2 hj.1 D hd
    refine hu.of_isClosed_subset (hC.isClosed.preimage (continuous_pow n)) ?_
    intro x hx
    by_contra hnot
    have away (j : ℕ) (hj : j ∈ Set.Ico 1 n) : x ^ j ∉ D :=
      fun hjx => hnot (Set.mem_iUnion₂.mpr ⟨j, hj, hjx⟩)
    obtain ⟨A, hc, ho, hs, cov⟩ :=
      wrap (x := x) (E := E) hn (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hx) away
    obtain ⟨B, hb, hprod, hsep⟩ := expandSet A hc ho hs
    have near (i : ↥B) : ∃ a ∈ A, i.val * a⁻¹ ∈ E := by
      obtain ⟨u, hu', v, hv, e⟩ := hprod i i.property
      rw [e]
      exact cov u hu' v hv
    obtain ⟨i, j, ne, hij⟩ := collision (A := A) (f := fun i : ↥B => i.val)
      (by simp [hc, hb]) near
    exact hsep i i.property j j.property (fun e => ne (Subtype.ext e)) hij

end

/-- A characterization for Poletskikh's question, valid without local solubility or local compactness. -/
theorem kourovka_9_44 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    (∀ n : ℕ, 0 < n → ∀ C : Set G, IsCompact C →
      IsCompact ((fun x : G => x ^ n) ⁻¹' C)) ↔
    (∀ r : ℕ, 2 ≤ r → ∀ K : Set G, IsCompact K →
      ∃ L : Set G, IsCompact L ∧
        ∀ A : Finset G, A.card = r → 1 ∈ A →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a * b⁻¹ ∉ L) →
          ∃ B : Finset G, B.card = r + 1 ∧
            (∀ b ∈ B, ∃ x ∈ A, ∃ y ∈ A, b = x * y) ∧
            (∀ a ∈ B, ∀ b ∈ B, a ≠ b → a * b⁻¹ ∉ K)) :=
  ⟨growth_of_layers, layers_of_growth⟩

end K944

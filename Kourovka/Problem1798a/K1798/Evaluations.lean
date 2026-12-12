import Mathlib

/-! The finite evaluation argument for Kourovka 17.98(a), Section 3. -/

namespace K1798

open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-- A pair (t,b) in R requires the witness evaluating to y at t to vanish at b.
The different rows t may use different witnesses. -/
private def evalRows (N : ℕ → Subgroup G) (hm : Monotone N) (P : Subgroup (G → G))
    (S : Finset G) (R : Finset (G × G)) : Subgroup G where
  carrier := {y | ∀ t ∈ S, ∃ w : G → G, w ∈ P ∧ (∃ i, ∀ z, w z ∈ N i) ∧
    (∀ b, (t,b) ∈ R → w b = 1) ∧ w t = y}
  one_mem' := by
    intro t _
    exact ⟨1, P.one_mem, ⟨0, fun _ => (N 0).one_mem⟩, fun _ _ => rfl, rfl⟩
  mul_mem' := by
    intro x y hx hy t ht
    obtain ⟨v, hv, ⟨i, hi⟩, hvR, hvx⟩ := hx t ht
    obtain ⟨w, hw, ⟨j, hj⟩, hwR, hwy⟩ := hy t ht
    refine ⟨v * w, P.mul_mem hv hw, ⟨max i j, ?_⟩, ?_, ?_⟩
    · intro z
      exact (N (max i j)).mul_mem (hm (le_max_left i j) (hi z))
        (hm (le_max_right i j) (hj z))
    · intro b hb
      rw [Pi.mul_apply, hvR b hb, hwR b hb, one_mul]
    · rw [Pi.mul_apply, hvx, hwy]
  inv_mem' := by
    intro x hx t ht
    obtain ⟨v, hv, ⟨i, hi⟩, hvR, hvx⟩ := hx t ht
    refine ⟨v⁻¹, P.inv_mem hv, ⟨i, fun z => (N i).inv_mem (hi z)⟩, ?_, ?_⟩
    · intro b hb
      rw [Pi.inv_apply, hvR b hb, inv_one]
    · rw [Pi.inv_apply, hvx]

/-- The extra vanishing condition on row t holds for the commutator with
the function z ↦ z b⁻¹. All other rows can use a constant second argument. -/
private lemma evalRows_insert (N : ℕ → Subgroup G) (hn : ∀ i, (N i).Normal)
    (hm : Monotone N) (P : Subgroup (G → G)) (hp : ∀ g : G, (fun _ : G => g) ∈ P)
    (hi : (fun x : G => x) ∈ P) (S : Finset G) (R : Finset (G × G))
    (y t b : G) (hy : y ∈ evalRows N hm P S R) [DecidableEq G] :
    ⁅y, t * b⁻¹⁆ ∈ evalRows N hm P S (insert (t,b) R) := by
  intro a ha
  obtain ⟨w, hw, ⟨i, hwi⟩, hwR, hwy⟩ := hy a ha
  let f : G → G := fun z => (if a = t then z else t) * b⁻¹
  have hf : f ∈ P := by
    by_cases h : a = t
    · simp only [f, ite_eq_left h]
      exact P.mul_mem hi (hp b⁻¹)
    · simp only [f, ite_eq_right h]
      exact hp (t * b⁻¹)
  have hcomm : (fun z => ⁅w z, f z⁆) ∈ P :=
    P.mul_mem (P.mul_mem (P.mul_mem hw hf) (P.inv_mem hw)) (P.inv_mem hf)
  refine ⟨_, hcomm, ⟨i, ?_⟩, ?_, ?_⟩
  · intro z
    rw [commutatorElement_def, mul_assoc (w z) (f z), mul_assoc (w z)]
    exact (N i).mul_mem (hwi z) ((hn i).conj_mem _ ((N i).inv_mem (hwi z)) (f z))
  · intro c hc
    rcases Finset.mem_insert.mp hc with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [f]
    · rw [hwR c h, commutatorElement_one_left]
  · have hfa : f a = t * b⁻¹ := by
      by_cases h : a = t <;> simp [f, h]
    rw [hwy, hfa]

/-- Uniform control of bounded polynomial functions produces a subgroup L
which escapes the chain and commutes modulo a single stage with t b⁻¹
for a suitable b in the evaluation set for each t in S. -/
theorem eval_bound {G : Type u} [Group G] (N : ℕ → Subgroup G)
    (hn : ∀ i, (N i).Normal) (hm : Monotone N)
    (hu : ∀ i, ∃ y, (∃ k, y ∈ N k) ∧ y ∉ N i) (P : Subgroup (G → G))
    (hp : ∀ g : G, (fun _ : G => g) ∈ P) (hi : (fun x : G => x) ∈ P)
    (B : Finset G) (j : ℕ)
    (hb : ∀ w : G → G, w ∈ P → (∃ i, ∀ t, w t ∈ N i) →
      (∀ b ∈ B, w b = 1) → ∀ t, w t ∈ N j)
    (S : Finset G) (hS : 1 ∈ S) :
    ∃ (L : Subgroup G) (n : ℕ), (∀ y ∈ L, ∃ k, y ∈ N k) ∧
      (∀ i, ∃ y ∈ L, y ∉ N i) ∧ ∀ t ∈ S, ∃ b ∈ B, ∀ y ∈ L, ⁅y, t * b⁻¹⁆ ∈ N n := by
  classical
  let D := S.product B
  let E := evalRows N hm P S
  let F := D.powerset.filter (fun R => ∀ i, ∃ y ∈ E R, y ∉ N i)
  have hF : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset D), ?_⟩⟩
    intro i
    obtain ⟨y, ⟨k, hy⟩, hni⟩ := hu i
    refine ⟨y, ?_, hni⟩
    intro t _
    exact ⟨fun _ => y, hp y, ⟨k, fun _ => hy⟩, by simp, rfl⟩
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hRD, hesc⟩ := Finset.mem_filter.mp hR
  have hsub : R ⊆ D := Finset.mem_powerset.mp hRD
  have hbound (t : G) : ∃ i, t ∈ S → ∃ b ∈ B, ∀ y ∈ E R, ⁅y, t * b⁻¹⁆ ∈ N i := by
    by_cases ht : t ∈ S
    · obtain ⟨y, hy, hyj⟩ := hesc j
      obtain ⟨w, hw, hwN, hwR, hwy⟩ := hy t ht
      have hmissing : ∃ b ∈ B, (t,b) ∉ R := by
        by_contra! h
        apply hyj
        rw [← hwy]
        exact hb w hw hwN (fun b hb' => hwR b (h b hb')) t
      obtain ⟨b, hbB, hbR⟩ := hmissing
      have hnew : ∃ i, ∀ z ∈ E (insert (t,b) R), z ∈ N i := by
        by_contra! h
        have hin : insert (t,b) R ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h⟩
          exact Finset.insert_subset (Finset.mk_mem_product ht hbB) hsub
        have hc := hmax _ hin
        rw [Finset.card_insert_of_notMem hbR] at hc
        exact Nat.not_succ_le_self _ hc
      obtain ⟨i, hi'⟩ := hnew
      exact ⟨i, fun _ => ⟨b, hbB, fun z hz =>
        hi' _ (evalRows_insert N hn hm P hp hi S R z t b hz)⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose k hk using hbound
  refine ⟨E R, S.sup k, ?_, hesc, ?_⟩
  · intro y hy
    obtain ⟨w, _, ⟨i, hwi⟩, _, hwy⟩ := hy 1 hS
    exact ⟨i, hwy ▸ hwi 1⟩
  · intro t ht
    obtain ⟨b, hbB, hcomm⟩ := hk t ht
    exact ⟨b, hbB, fun y hy => hm (Finset.le_sup (f := k) ht) (hcomm y hy)⟩

end K1798

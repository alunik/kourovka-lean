import Poizat.Lift

namespace Poizat
open Filter Set
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] {F : Set G} {m : ℕ}

/-- Keep the order-r tests fixed from stage r onwards. -/
theorem hierarchy {p : Ultrafilter G} (hf : ∀ s : Set G, s.Finite → sᶜ ∈ p)
    (hw : ∀ A ∈ p, ball m (F ∪ A) = Set.univ) : ∃ T, System F T := by
  let State (k : ℕ) := {T : Tests G // Layer F k T}
  have hstep (k : ℕ) (d : State k) : ∃ e : State (k+1), ∀ r ≤ k, e.val r = d.val r := by
    obtain ⟨T', h, he⟩ := step hw d.property
    exact ⟨⟨T', h⟩, he⟩
  choose next eq using hstep
  obtain ⟨T₀, ht₀⟩ := start hf F
  let states : (k : ℕ) → State k := Nat.rec (motive := State) ⟨T₀, ht₀⟩ next
  let T : Tests G := fun k => (states k).val k
  have stable {r k : ℕ} (hr : r ≤ k) : (states k).val r = T r := by
    induction k, hr using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (eq k (states k) r hk).trans ih
  refine ⟨T, fun r => (states r).property.1.fin r le_rfl,
    fun r => (states r).property.1.bound r le_rfl, ?_, ?_, ?_⟩
  · rw [← stable (le_refl 0), (states 0).property.1.zero]
    exact Set.mem_singleton _
  · intro a b U hu V hv
    rw [← stable (Nat.le_add_right a b)] at hu
    rw [← stable (Nat.le_add_left b a)] at hv
    exact (states (a+b)).property.1.prod a b le_rfl _ hu _ hv
  · intro k g D
    obtain ⟨N, Q, hq, hc⟩ := (states k).property.2
    refine ⟨Q g, ?_, (hq g D).mono fun _ h => h.2⟩
    intro r hr P hp
    exact hc g r hr P (by rwa [stable hr])

end
end Poizat

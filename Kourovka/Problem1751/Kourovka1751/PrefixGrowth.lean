import Kourovka1751.PrefixTerminal

/-! The one-sided growth estimate. Every escaping ultrafilter either has
arbitrarily many escaping letters or has a countably incomplete terminal
prefix image. A single maximum controls all cases. -/

noncomputable section
open Set Filter Topology
namespace K1751.Pfx
universe u

private theorem growOne {α : Type u} (p : Ultrafilter α) (hn : ¬ DecidesNat p) :
    ∃ g : α → ℕ, ∀ i : ℕ, ∀ᶠ x in (p : Filter α), i < g x := by
  obtain ⟨g, hg⟩ := not_forall.mp hn
  have hne (n : ℕ) : ∀ᶠ x in (p : Filter α), g x ≠ n :=
    Ultrafilter.eventually_not.mpr (fun h => hg ⟨n,h⟩)
  refine ⟨g, fun i => ?_⟩
  induction i with
  | zero =>
    filter_upwards [hne 0] with x hx
    exact Nat.pos_of_ne_zero hx
  | succ i ih =>
    filter_upwards [ih, hne (i+1)] with x hx hne'
    omega

private theorem growFinite {α : Type u} (P : Set (Ultrafilter α)) (hf : P.Finite) :
    ∃ g : α → ℕ, ∀ p ∈ P, ¬ DecidesNat p →
      ∀ i : ℕ, ∀ᶠ x in (p : Filter α), i < g x := by
  classical
  induction P, hf using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert q P _ _ ih =>
    obtain ⟨g, hg⟩ := ih
    by_cases e : DecidesNat q
    · refine ⟨g, ?_⟩
      intro p hp hn
      rcases mem_insert_iff.mp hp with rfl | hp'
      · exact (hn e).elim
      exact hg _ hp' hn
    obtain ⟨f, hq⟩ := growOne q e
    refine ⟨fun x => max (f x) (g x), ?_⟩
    intro p hp hn i
    rcases mem_insert_iff.mp hp with rfl | hp'
    · exact (hq i).mono fun _ h => h.trans_le (le_max_left _ _)
    exact (hg _ hp' hn i).mono fun _ h => h.trans_le (le_max_right _ _)

variable {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LinearOrder I] [OrderBot I] [WellFoundedLT I]
  {B : Subgroup G} {R : Ranks G I B}

theorem growth {k : ℕ} (hb : Bound G k) (hc : (B : Set G).Countable)
    (W : Words R) (hst : Stable W) : Growth R := by
  classical
  choose g hg using fun d : ℕ => growFinite _ (finite_images hb W hst d)
  let F (x : G) := (Finset.range (W.n ⊥ x + 1)).sup (fun d => d + g d (W.cut d x))
  refine ⟨F, fun a i => ?_⟩
  have high : ∀ᶠ y in 𝓝 (1 : G),
      y ∉ B → ∃ d, d ≤ W.n a y ∧ i < d + g d (W.cut d y) := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro p hp
    change ∀ᶠ y in (p : Filter G), y ∉ B → ∃ d, d ≤ W.n a y ∧ i < d + g d (W.cut d y)
    apply Ultrafilter.eventually_imp.mpr
    intro hoff
    by_cases hall : ∀ d, Esc W d p
    · filter_upwards [(hall (i+1)).2 a] with x hx
      exact ⟨i+1, hx, by omega⟩
    obtain ⟨d, hd, he, b, hlen⟩ := terminal W p hp hoff hall
    have hinc := terminal_incomplete hb hc W hd he b hlen
    have hlarge : ∀ᶠ x in (p : Filter G), i < g d (W.cut d x) :=
      hg d _ ⟨p, he, rfl⟩ hinc i
    filter_upwards [he.2 a, hlarge] with x hx h
    exact ⟨d, hx, by omega⟩
  filter_upwards [R.small a, high] with v hv hv'
  intro hB
  refine ⟨lt_of_not_ge (fun hle => hB (hv hle)), ?_⟩
  obtain ⟨d, hd, hi⟩ := hv' hB
  intro h hh
  have hl : d ≤ W.n ⊥ (v * h) := by
    refine le_trans ?_ (W.mono (show (⊥ : I) ≤ a from bot_le) (v * h))
    rw [(W.keep a v h hh).1]
    exact hd
  have key : d + g d (W.cut d (v * h)) ≤ F (v*h) :=
    Finset.le_sup (f := fun n => n + g n (W.cut n (v*h)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  rw [hst a v h d hh hd] at key
  exact hi.trans_le key

end K1751.Pfx

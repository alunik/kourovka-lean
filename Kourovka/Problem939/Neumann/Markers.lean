import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.SetTheory.Cardinal.Continuum

/-! Increasing markers modulo one nonprincipal ultrafilter, with a common row bound. -/

namespace Neumann

open Cardinal Filter

private abbrev MarkerRow := Σ n : ℕ, Set (Fin n) → Fin (n + 1)

private def cutCode {α : Type} (r : α ↪ Set ℕ) (n : ℕ) (a : α) : Set (Fin n) :=
  Fin.val ⁻¹' r a

/-- A sufficiently long initial segment distinguishes any finite family of codes. -/
private theorem separateCodes {α : Type} (r : α ↪ Set ℕ) (s : Finset α) :
    ∀ᶠ n in atTop, Function.Injective (fun a : s => cutCode r n a) := by
  change ∀ᶠ n in atTop, ∀ a c : s, cutCode r n a = cutCode r n c → a = c
  refine eventually_all.mpr fun a => eventually_all.mpr fun c => ?_
  by_cases h : a = c
  · exact Eventually.of_forall fun _ _ => h
  have hne : r a ≠ r c := fun he => h (Subtype.ext (r.injective he))
  obtain ⟨k, hk⟩ := not_forall.mp (mt Set.ext hne)
  exact (eventually_gt_atTop k).mono fun _ hn he =>
    (hk (Set.ext_iff.mp he ⟨k, hn⟩)).elim

private def markerScore {α : Type} (r : α ↪ Set ℕ) (t : MarkerRow) (a : α) : ℕ :=
  (t.2 (cutCode r t.1 a)).val

/-- Rank the given finite family in its own order, then extend the table arbitrarily. -/
private theorem markerRowExists {α : Type} [LinearOrder α] (r : α ↪ Set ℕ)
    (s : Finset α) (k : ℕ) :
    ∃ t : MarkerRow, k ≤ t.1 ∧
      ∀ a ∈ s, ∀ c ∈ s, a < c → markerScore r t a < markerScore r t c := by
  classical
  obtain ⟨n, hn, hk, hs⟩ := ((separateCodes r s).and
    ((eventually_ge_atTop k).and (eventually_ge_atTop s.card))).exists
  let p : s → Set (Fin n) := fun a => cutCode r n a
  let rank : s → Fin (n + 1) := fun a =>
    ⟨(s.filter (· < a.val)).card, Nat.lt_succ_of_le ((s.card_filter_le _).trans hs)⟩
  let t : MarkerRow := ⟨n, Function.extend p rank (fun _ => 0)⟩
  have eval (a : s) : markerScore r t a = (s.filter (· < a.val)).card :=
    congrArg Fin.val (hn.extend_apply rank (fun _ => 0) a)
  refine ⟨t, hk, fun a ha c hc hac => ?_⟩
  rw [eval ⟨a, ha⟩, eval ⟨c, hc⟩]
  apply Finset.card_lt_card
  constructor
  · intro d hd
    obtain ⟨hd, hda⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd, lt_trans hda hac⟩
  · intro hsub
    exact lt_irrefl a (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ha, hac⟩))).2

/-- Realize a linear order of size at most continuum by bounded natural-valued
markers on countably many rows, strictly increasing modulo a free ultrafilter. -/
theorem markers (α : Type) [LinearOrder α] (h : Cardinal.mk α ≤ 𝔠) :
    ∃ (U : Ultrafilter ℕ) (f : α → ℕ → ℕ) (b : ℕ → ℕ),
      (∀ i : ℕ, ∀ᶠ t in U, t ≠ i) ∧ (∀ a t, f a t ≤ b t) ∧
        (∀ a c, a < c → ∀ᶠ t in U, f a t < f c t) := by
  classical
  obtain ⟨r⟩ := (Cardinal.le_def α (Set ℕ)).mp (h.trans_eq Cardinal.mk_set_nat.symm)
  obtain ⟨e, he⟩ := exists_surjective_nat MarkerRow
  let f := fun a i => markerScore r (e i) a
  let b := fun i => (e i).1
  have witness (x : Finset α × ℕ) :
      ∃ i, x.2 ≤ b i ∧ ∀ a ∈ x.1, ∀ c ∈ x.1, a < c → f a i < f c i := by
    obtain ⟨t, ht⟩ := markerRowExists r x.1 x.2
    obtain ⟨i, rfl⟩ := he t
    exact ⟨i, ht⟩
  let g := fun x => (witness x).choose
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.map g atTop)
  refine ⟨U, f, b, ?_, fun a i => Nat.le_of_lt_succ ((e i).2 (cutCode r _ a)).isLt, ?_⟩
  · intro i
    apply Eventually.filter_mono hU
    refine eventually_map.mpr (eventually_atTop.mpr ⟨(∅, b i + 1), fun x hx => ?_⟩)
    have hlt : b i < b (g x) := hx.2.trans (witness x).choose_spec.1
    exact ne_of_apply_ne b hlt.ne'
  · intro a c hac
    apply Eventually.filter_mono hU
    refine eventually_map.mpr (eventually_atTop.mpr ⟨({a, c}, 0), fun x hx => ?_⟩)
    exact (witness x).choose_spec.2 a (hx.1 (by simp)) c (hx.1 (by simp)) hac

end Neumann

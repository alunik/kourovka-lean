import Poizat.Tests
import Poizat.Uniform
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

open Filter Set
open scoped Classical Pointwise

namespace Poizat
variable {G : Type*} [Group G]

/-- Members of the ball for almost every possible future block. -/
private def excluded (n : ℕ) (t : Finset G) (U : Blocks G) : Set G :=
  {z | ∀ᶠ y in (U : Filter (Finset G)), z ∈ ball n (↑(t ∪ y) : Set G)}

private theorem excluded_finite {F : Set G} {T : Tests G} (sys : System F T)
    (n : ℕ) (t : Finset G) (b : ℕ) (U : Blocks G) (hU : U ∈ T b) :
    (excluded n t U).Finite := by
  by_contra h
  have hinf : (excluded n t U).Infinite := h
  obtain ⟨d, hd, hcard⟩ := hinf.exists_subset_card_eq
    ((t.card + b + (t.card + b) + 1) ^ n + 1)
  have hall : ∀ᶠ y in (U : Filter (Finset G)), ∀ z ∈ d,
      z ∈ ball n (↑(t ∪ y) : Set G) :=
    (eventually_all_finset d).mpr (fun _ hz => hd hz)
  obtain ⟨y, hy, hdy⟩ := ((sys.bound b U hU).and hall).exists
  let s := t ∪ y
  have hsub : d ⊆ (insert 1 (s ∪ s⁻¹)) ^ n := by
    apply Finset.coe_subset.mp
    rw [Finset.coe_pow, Finset.coe_insert, Finset.coe_union, Finset.coe_inv]
    exact fun z hz => hdy z hz
  have hs : s.card ≤ t.card + b :=
    (Finset.card_union_le t y).trans (Nat.add_le_add_left hy _)
  have hle : d.card ≤ (t.card + b + (t.card + b) + 1) ^ n := by
    refine (Finset.card_le_card hsub).trans (Finset.card_pow_le.trans ?_)
    apply Nat.pow_le_pow_left
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_inv]
    exact Nat.add_le_add hs hs
  rw [hcard] at hle
  exact Nat.not_succ_le_self _ hle

/-- Each test charges both the used letters of the prefix and the future block
against the available word length. -/
private def Avoid (T : Tests G) (n : ℕ) (z : G) (D : Finset G) : Prop :=
  ∀ t ⊆ D, ∀ b : ℕ, t.card + b ≤ n → ∀ U ∈ T b,
    ∀ᶠ y in (U : Filter (Finset G)), z ∉ ball n (↑(t ∪ y) : Set G)

private theorem new_witness [Infinite G] {F : Set G} {T : Tests G}
    (sys : System F T) (n : ℕ) (D : Finset G) :
    ∃ z, Avoid T n z D := by
  have hfin : (⋃ t ∈ (↑D.powerset : Set (Finset G)), ⋃ b ∈ Iic n,
      ⋃ U ∈ T b, excluded n t U).Finite := by
    apply D.powerset.finite_toSet.biUnion
    intro t _
    apply (finite_Iic n).biUnion
    intro b _
    exact (sys.fin b).biUnion (excluded_finite sys n t b)
  obtain ⟨z, hz⟩ := hfin.exists_notMem
  refine ⟨z, ?_⟩
  intro t ht b hb U hU
  apply Ultrafilter.eventually_not.mpr
  intro h
  apply hz
  refine mem_iUnion₂.mpr ⟨t, Finset.mem_powerset.mpr ht, ?_⟩
  refine mem_iUnion₂.mpr ⟨b, mem_Iic.mpr (by omega), ?_⟩
  exact mem_iUnion₂.mpr ⟨U, hU, h⟩

private theorem preserve {F : Set G} {T : Tests G} (sys : System F T)
    {k : ℕ} {Q : Blocks G} (hq : Covers T k Q) {n : ℕ} (hn : n ≤ k)
    {z : G} {D : Finset G} (hold : Avoid T n z D) :
    ∀ᶠ x in (Q : Filter (Finset G)), Avoid T n z (D ∪ x) := by
  -- Gather all the old supports, budgets and future tests before choosing x.
  have hgood : ∀ᶠ x in (Q : Filter (Finset G)), ∀ t ∈ D.powerset,
      ∀ b ∈ Iic n, ∀ U ∈ T b, ∀ v ⊆ x, t.card + v.card + b ≤ n →
      ∀ᶠ y in (U : Filter (Finset G)), z ∉ ball n (↑(t ∪ (v ∪ y)) : Set G) := by
    apply (eventually_all_finset _).mpr
    intro t ht
    apply (finite_Iic n).eventually_all.mpr
    intro b _
    apply (sys.fin b).eventually_all.mpr
    intro U hU
    by_cases htb : t.card + b ≤ n
    · let a := n - (t.card + b)
      have ha : a ≤ k := (Nat.sub_le _ _).trans hn
      have hq' := hq a ha (fun v => ∀ᶠ y in (U : Filter (Finset G)),
          z ∉ ball n (↑(t ∪ (v ∪ y)) : Set G)) (by
        intro V hV
        apply (ev_join (U := V) (V := U) (P := fun d => z ∉ ball n (↑(t ∪ d) : Set G))).mp
        exact hold t (Finset.mem_powerset.mp ht) (a + b) (by unfold a; omega)
          _ (sys.prod a b V hV U hU))
      exact hq'.mono fun _ hx v hv hb => hx v hv (by unfold a; omega)
    · exact Eventually.of_forall fun _ v _ hb => False.elim (htb (by omega))
  refine hgood.mono ?_
  intro x hx s hs b hb U hU
  have hv : s \ D ⊆ x := by
    intro g hg
    obtain ⟨hgs, hgd⟩ := Finset.mem_sdiff.mp hg
    exact (Finset.mem_union.mp (hs hgs)).resolve_left hgd
  have ht : s ∩ D ∈ D.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hs' := Finset.card_sdiff_add_card_inter s D
  have h := hx _ ht b (mem_Iic.mpr (by omega)) U hU _ hv (by omega)
  refine h.mono fun y hy => ?_
  rw [← Finset.union_assoc, Finset.union_comm (s ∩ D), Finset.sdiff_union_inter] at hy
  exact hy

/-- The saved witnesses at the start of stage n are those below n. -/
private structure Round (T : Tests G) (n : ℕ) where
  letters : Finset G
  witness : ℕ → G
  misses : ∀ i < n, Avoid T i (witness i) letters

private theorem add_round [Infinite G] {F : Set G} {T : Tests G}
    (sys : System F T) (n : ℕ) (g : G) (d : Round T n) :
    ∃ e : Round T (n + 1), d.letters ⊆ e.letters ∧ ¬e.letters ⊆ d.letters ∧
      g ∈ Subgroup.closure (F ∪ (↑e.letters : Set G)) ∧
      ∀ i < n, e.witness i = d.witness i := by
  obtain ⟨z, hz⟩ := new_witness sys n d.letters
  let w := fun i => if i = n then z else d.witness i
  have hw : ∀ i ≤ n, Avoid T i (w i) d.letters := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · simpa [w] using hz
    · simpa [w, hi.ne] using d.misses i hi
  obtain ⟨Q, hQ, hgen⟩ := sys.realize n g d.letters
  have hkeep : ∀ᶠ x in (Q : Filter (Finset G)), ∀ i ∈ Iic n,
      Avoid T i (w i) (d.letters ∪ x) := by
    apply (finite_Iic n).eventually_all.mpr
    exact fun i hi => preserve sys hQ hi (hw i hi)
  obtain ⟨x, ⟨hx, hfresh⟩, hall⟩ := (hgen.and hkeep).exists
  refine ⟨⟨d.letters ∪ x, w, fun i hi => hall i (mem_Iic.mpr (Nat.le_of_lt_succ hi))⟩,
    Finset.subset_union_left, ?_, ?_, ?_⟩
  · exact fun h => hfresh (Finset.Subset.trans Finset.subset_union_right h)
  · exact Subgroup.closure_mono (Set.union_subset_union Subset.rfl
      (Finset.coe_subset.mpr Finset.subset_union_right)) hx
  · intro i hi
    exact ite_eq_right hi.ne

omit [Group G] in
private theorem subset_stage (d : ℕ → Finset G) (hd : Monotone d) (s : Finset G)
    (hs : (↑s : Set G) ⊆ ⋃ n, (↑(d n) : Set G)) : ∃ n, s ⊆ d n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert a s _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨n, hn⟩ := ih hs.2
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs.1
      refine ⟨max n m, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
      · exact (hd (le_max_right n m)) (Finset.mem_coe.mp hm)
      · exact Finset.Subset.trans hn (hd (le_max_left n m))

/-- Diagonal fusion of blocks. At each radius the empty future block test
excludes every word of that length representing the saved witness. -/
theorem fusion [Countable G] [Infinite G] {F : Set G} (hf : F.Finite)
    {T : Tests G} (sys : System F T) : ¬Fast G := by
  obtain ⟨g, hsurj⟩ := exists_surjective_nat G
  choose next hnext using fun n d => add_round sys n (g n) d
  let init : Round T 0 := ⟨hf.toFinset, fun _ => 1, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  let seq : (n : ℕ) → Round T n := Nat.rec (motive := Round T) init next
  let d := fun n => (seq n).letters
  have step (n : ℕ) : d n ⊆ d (n + 1) ∧ ¬d (n + 1) ⊆ d n ∧
      g n ∈ Subgroup.closure (F ∪ (↑(d (n + 1)) : Set G)) ∧
      ∀ i < n, (seq (n + 1)).witness i = (seq n).witness i := hnext n (seq n)
  have hd : Monotone d := monotone_nat_of_le_succ (fun n => (step n).1)
  let S := ⋃ n, (↑(d n) : Set G)
  have sub (n : ℕ) : (↑(d n) : Set G) ⊆ S := Set.subset_iUnion (fun k => (↑(d k) : Set G)) n
  have hS : S.Infinite := by
    intro hfin
    obtain ⟨n, hn⟩ := subset_stage d hd hfin.toFinset (by rw [hfin.coe_toFinset])
    exact (step n).2.1 (Finset.coe_subset.mp ((sub (n + 1)).trans
      (by rw [← hfin.coe_toFinset]; exact Finset.coe_subset.mpr hn)))
  have hgen : Subgroup.closure S = ⊤ := by
    have hF : F ⊆ S := by
      rw [← hf.coe_toFinset]
      exact sub 0
    apply (Subgroup.eq_top_iff' _).mpr
    intro a
    obtain ⟨n, rfl⟩ := hsurj a
    exact Subgroup.closure_mono (Set.union_subset hF (sub (n + 1))) (step n).2.2.1
  intro hfast
  obtain ⟨i, hi⟩ := hfast S hS hgen
  let z := (seq (i + 1)).witness i
  have stable (m : ℕ) (hm : i + 1 ≤ m) : (seq m).witness i = z := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((step n).2.2.2 i hn).trans ih
  have hz : z ∈ ball i S := by rw [hi]; exact Set.mem_univ _
  obtain ⟨t, ht, hsub, hzt⟩ := support hz
  obtain ⟨n, hn⟩ := subset_stage d hd t hsub
  let m := max n (i + 1)
  have hm : i + 1 ≤ m := le_max_right _ _
  have hav := (seq m).misses i hm
  rw [stable m hm] at hav
  have ht' : t ⊆ d m := Finset.Subset.trans hn (hd (le_max_left _ _))
  have h := hav t ht' 0 (by omega) _ sys.zero
  rw [Ultrafilter.coe_pure, Filter.eventually_pure, Finset.union_empty] at h
  exact h hzt

end Poizat

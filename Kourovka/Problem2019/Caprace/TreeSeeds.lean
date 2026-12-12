import Caprace.TreeStats
import Caprace.Weight
import Mathlib.Order.Interval.Finset.Nat

/-!
# The seed layout of an ordered excursion tree

The parameter h counts the number of additional continuation steps above
the current root. At a unique leader these steps pass to that child together
with one extra step. A leaf or a height tie starts a new seed. The proof
numbers the horizontal positions by consecutive natural numbers.
-/

noncomputable section
namespace Caprace.ExcTree

open scoped Classical
open Finset Filter

variable {d : ℕ} {ts : List ExcTree} {s : Bool}

mutual
theorem retained_min_size (d : ℕ) : ∀ (t : ExcTree), Retained d t →
    0 < t.height → d ≤ t.bCount
  | .bstep _, _, h => by simp at h
  | .node _ ts, hr, _ => by
    obtain ⟨hl, ha⟩ := (retained_node _ _ _).mp hr
    by_cases hz : maxHeight ts = 0
    · exact hl hz
    · exact retainedAll_min_size d ts ha (Nat.pos_of_ne_zero hz)

theorem retainedAll_min_size (d : ℕ) : ∀ (ts : List ExcTree), RetainedAll d ts →
    0 < maxHeight ts → d ≤ bSteps ts
  | [], _, h => by simp at h
  | t :: ts, hr, h => by
    obtain ⟨ht, _, hs⟩ := (retainedAll_cons _ _ _).mp hr
    by_cases hp : 0 < t.height
    · exact (retained_min_size d t ht hp).trans (Nat.le_add_right _ _)
    · have hm : 0 < maxHeight ts := by simp only [maxHeight_cons] at h; omega
      exact (retainedAll_min_size d ts hs hm).trans (Nat.le_add_left _ _)
end

/-- The proper-subtree test bounds the height of any nonempty side forest
strictly by the horizontal count. -/
theorem retainedAll_height_lt (hr : RetainedAll d ts) (ht : 0 < maxHeight ts) :
    maxHeight ts < bSteps ts := by
  induction ts with
  | nil => simp at ht
  | cons t ts ih =>
    obtain ⟨_, hb, hs⟩ := (retainedAll_cons _ _ _).mp hr
    have hh := height_le_nodes t
    have hh' : maxHeight ts ≤ bSteps ts := by
      by_cases hp : 0 < maxHeight ts
      · exact (ih hs hp).le
      · omega
    simp only [aCount] at hb
    simp only [maxHeight_cons, bSteps_cons]
    omega

theorem retained_height_le_bCount (hd : 0 < d) (hr : Retained d (node s ts)) :
    (node s ts).height ≤ (node s ts).bCount := by
  obtain ⟨hl, ha⟩ := (retained_node _ _ _).mp hr
  simp only [height_node, bCount_node]
  by_cases hp : 0 < maxHeight ts
  · exact retainedAll_height_lt ha hp
  · have := hl (by omega)
    omega

/-- The left and right lists together contain a tallest child whenever a
positive-height child is distinguished at a node with no unique leader. -/
theorem tied_size_growth {l r : List ExcTree} {t : ExcTree}
    (hr : RetainedAll d (l ++ t :: r)) (hseed : ¬ UniqueLeader (l ++ t :: r))
    (ht : 0 < t.height) :
    t.bCount + (maxHeight (l ++ t :: r) + 1) ≤ bSteps (l ++ t :: r) := by
  have hh : t.height ≤ maxHeight (l ++ r) := by
    by_contra! h
    simp only [maxHeight_append] at h
    exact hseed ⟨l, t, r, rfl, by omega, by omega⟩
  obtain ⟨hl, htr⟩ := (retainedAll_append _ _ _).mp hr
  have hrs := ((retainedAll_cons _ _ _).mp htr).2.2
  have hside := retainedAll_height_lt ((retainedAll_append d l r).2 ⟨hl, hrs⟩)
    (ht.trans_le hh)
  simp only [bSteps_append, bSteps_cons, maxHeight_append, maxHeight_cons] at hh hside ⊢
  omega

/-- Pass h+1 to the unique tallest child when one exists. -/
def leadLength (H h : ℕ) (t : ExcTree) : ℕ := if t.height = H then h+1 else 0

mutual
/-- Sum of charges with h further steps allocated to the chain through t. -/
def chainCost (P : ℕ → ℕ → ℝ) : ExcTree → ℕ → ℝ
  | .bstep _, _ => 0
  | .node _ ts, h =>
      if UniqueLeader ts then
        forestCost P ts (leadLength (maxHeight ts) h)
      else
        P (bSteps ts) h + forestCost P ts (fun _ => 0)

/-- Each child receives the external length specified by k. -/
def forestCost (P : ℕ → ℕ → ℝ) : List ExcTree → (ExcTree → ℕ) → ℝ
  | [], _ => 0
  | t :: ts, k => chainCost P t (k t) + forestCost P ts k
end

@[simp] theorem chainCost_bstep (P : ℕ → ℕ → ℝ) (s : Bool) (h : ℕ) :
    chainCost P (bstep s) h = 0 := rfl

theorem chainCost_node (P : ℕ → ℕ → ℝ) (s : Bool) (ts : List ExcTree) (h : ℕ) :
    chainCost P (node s ts) h =
      if UniqueLeader ts then forestCost P ts (leadLength (maxHeight ts) h)
      else P (bSteps ts) h + forestCost P ts (fun _ => 0) := rfl

@[simp] theorem forestCost_nil (P : ℕ → ℕ → ℝ) (k : ExcTree → ℕ) :
    forestCost P [] k = 0 := rfl

@[simp] theorem forestCost_cons (P : ℕ → ℕ → ℝ) (t : ExcTree)
    (ts : List ExcTree) (k : ExcTree → ℕ) :
    forestCost P (t :: ts) k = chainCost P t (k t) + forestCost P ts k := rfl

/-- A seed occurrence is recorded by its horizontal positions, its own
height, and the number of continuation steps assigned to it. -/
structure SeedRow where
  pos : Finset ℕ
  level : ℕ
  steps : ℕ

def SeedRow.cost (P : ℕ → ℕ → ℝ) (i : SeedRow) : ℝ := P i.pos.card i.steps

/-- A witness for a given total charge on the interval [x,x+n). -/
def HasLayout (d x n : ℕ) (P : ℕ → ℕ → ℝ) (cost : ℝ)
    (inside : SeedRow → Prop) : Prop :=
  ∃ T : Finset SeedRow,
    SeedLayout d (Ico x (x+n)) T SeedRow.pos SeedRow.level ∧
    (∀ i ∈ T, inside i) ∧ (∑ i ∈ T, i.cost P) = cost

namespace HasLayout

variable {x n m : ℕ} {P : ℕ → ℕ → ℝ} {c e : ℝ}
  {A B F : SeedRow → Prop}

theorem empty (d x n : ℕ) (P : ℕ → ℕ → ℝ) (A : SeedRow → Prop) :
    HasLayout d x n P 0 A := by
  refine ⟨∅, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp

theorem weaken (ha : HasLayout d x n P c A) (h : ∀ i, A i → F i) :
    HasLayout d x n P c F := by
  obtain ⟨T, hl, hi, he⟩ := ha
  exact ⟨T, hl, fun i hmem => h i (hi i hmem), he⟩

theorem append (hd : 0 < d)
    (ha : HasLayout d x n P c A) (hb : HasLayout d (x+n) m P e B)
    (hleft : ∀ i, A i → F i) (hright : ∀ i, B i → F i) :
    HasLayout d x (n+m) P (c+e) F := by
  obtain ⟨T, ht, hit, het⟩ := ha
  obtain ⟨V, hv, hiv, hev⟩ := hb
  have sep : ∀ i ∈ T, ∀ l ∈ V, ∀ a, a ∈ i.pos → a ∈ l.pos → False := by
    intro i hi l hl a hia hla
    have h₁ := (mem_Ico.mp (ht.subset i hi hia)).2
    have h₂ := (mem_Ico.mp (hv.subset l hl hla)).1
    exact (Nat.not_le_of_gt h₁) h₂
  have dis : Disjoint T V := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hd.trans_le (ht.min_size i hi))
    exact sep i hi i hi' a ha ha
  refine ⟨T ∪ V, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi a ha
    rcases mem_union.mp hi with h|h
    · have := mem_Ico.mp (ht.subset i h ha)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · have := mem_Ico.mp (hv.subset i h ha)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    exact (mem_union.mp hi).elim (ht.min_size i) (hv.min_size i)
  · intro i hi l hl ne a hia hla
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hl with hl|hl
    · exact ht.shared i hi l hl ne a hia hla
    · exact (sep i hi l hl a hia hla).elim
    · exact (sep l hl i hi a hla hia).elim
    · exact hv.shared i hi l hl ne a hia hla
  · intro i hi
    exact (mem_union.mp hi).elim (fun h => hleft i (hit i h)) (fun h => hright i (hiv i h))
  · rw [sum_union dis, het, hev]

theorem addRoot (ha : HasLayout d x n P c A) {j : ℕ} (h : ℕ)
    (hd : d ≤ n) (ht : ∀ i, A i → i.level < j ∧ i.pos.card + j ≤ n)
    (hsub : ∀ i, A i → F i) (hroot : F ⟨Ico x (x+n), j, h⟩) :
    HasLayout d x n P (P n h + c) F := by
  obtain ⟨T, ht', hit, het⟩ := ha
  let r : SeedRow := ⟨Ico x (x+n), j, h⟩
  have hcard : r.pos.card = n := by simp [r, Nat.card_Ico]
  have hstep : ∀ i ∈ T, SeedStep (fun k : SeedRow => k.pos.card) SeedRow.level i r := by
    intro i hi
    obtain ⟨hj, hw⟩ := ht i (hit i hi)
    exact ⟨hj, hw.trans hcard.ge⟩
  have hn : r ∉ T := fun hr => (lt_irrefl r.level) (hstep r hr).1
  refine ⟨insert r T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact Subset.rfl
    · exact ht'.subset i hi
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hd.trans hcard.ge
    · exact ht'.min_size i hi
  · intro i hi l hl ne a hia hla
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hl with rfl|hl
    · exact (ne rfl).elim
    · exact Or.inr (hstep _ hl)
    · exact Or.inl (hstep _ hi)
    · exact ht'.shared i hi l hl ne a hia hla
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hroot
    · exact hsub i (hit i hi)
  · rw [sum_insert hn, het, SeedRow.cost, hcard]

end HasLayout

private theorem split_positive : ∀ ts : List ExcTree, 0 < maxHeight ts →
    ∃ (l : List ExcTree) (t : ExcTree) (r : List ExcTree),
      ts = l ++ t :: r ∧ maxHeight l = 0 ∧ 0 < t.height
  | [], h => by simp at h
  | t :: ts, h => by
    by_cases ht : 0 < t.height
    · exact ⟨[], t, ts, rfl, rfl, ht⟩
    · have hm : 0 < maxHeight ts := by simp only [maxHeight_cons] at h; omega
      obtain ⟨l, u, r, he, hl, hu⟩ := split_positive ts hm
      exact ⟨t :: l, u, r, by rw [he]; rfl, by simp only [maxHeight_cons]; omega, hu⟩

theorem two_nodes_of_tie (hs : ¬ UniqueLeader ts) (hm : 0 < maxHeight ts) :
    ∃ (l : List ExcTree) (t : ExcTree) (m : List ExcTree) (u : ExcTree) (r : List ExcTree),
      ts = l ++ t :: (m ++ u :: r) ∧ t.height ≠ 0 ∧ u.height ≠ 0 := by
  obtain ⟨l, t, r, he, hl, ht⟩ := split_positive ts hm
  have hr : 0 < maxHeight r := by
    by_contra! h
    exact hs ⟨l, t, r, he, by omega, by omega⟩
  obtain ⟨m, u, rs, hr', _, hu⟩ := split_positive r hr
  exact ⟨l, t, m, u, rs, by rw [he, hr'], by omega, by omega⟩

/-- A seed occurring in t has positive level, and its height and size are
bounded by those of t. -/
def InsideTree (t : ExcTree) (i : SeedRow) : Prop :=
  0 < i.level ∧ i.level ≤ t.height ∧ i.pos.card ≤ t.bCount

def InsideForest (ts : List ExcTree) (i : SeedRow) : Prop :=
  ∃ (l : List ExcTree) (t : ExcTree) (r : List ExcTree),
    ts = l ++ t :: r ∧ InsideTree t i

private theorem inside_parent {i : SeedRow} (s : Bool) (hi : InsideForest ts i) :
    InsideTree (node s ts) i := by
  obtain ⟨l, t, r, rfl, hp, hh, hs⟩ := hi
  unfold InsideTree
  simp only [height_node, maxHeight_append, maxHeight_cons, bCount_node, bSteps_append,
    bSteps_cons]
  omega

private theorem inside_tied {i : SeedRow} (hr : RetainedAll d ts)
    (hseed : ¬ UniqueLeader ts) (hi : InsideForest ts i) :
    i.level < maxHeight ts + 1 ∧ i.pos.card + (maxHeight ts + 1) ≤ bSteps ts := by
  obtain ⟨l, t, r, rfl, hp, hh, hs⟩ := hi
  have hb := tied_size_growth hr hseed (hp.trans_le hh)
  constructor
  · simp only [maxHeight_append, maxHeight_cons]
    omega
  · exact (Nat.add_le_add_right hs _).trans hb

mutual
/-- The full assigned chain cost is represented by a valid seed layout. -/
theorem tree_layout (P : ℕ → ℕ → ℝ) (hd : 0 < d) :
    ∀ (t : ExcTree), Retained d t → ∀ (x h : ℕ),
      HasLayout d x t.bCount P (chainCost P t h) (InsideTree t)
  | .bstep _, _, x, _ => HasLayout.empty _ x _ _ _
  | .node s ts, hr, x, h => by
    have ha := ((retained_node _ _ _).mp hr).2
    have hmin := retained_min_size d (node s ts) hr (by simp)
    rw [chainCost_node, bCount_node]
    by_cases hs : UniqueLeader ts
    · rw [ite_eq_left hs]
      exact (forest_layout P hd ts ha x (leadLength (maxHeight ts) h)).weaken
        (fun _ hi => inside_parent s hi)
    · rw [ite_eq_right hs]
      refine (forest_layout P hd ts ha x (fun _ => 0)).addRoot (j := maxHeight ts + 1)
        h hmin (fun _ hi => inside_tied ha hs hi) (fun _ hi => inside_parent s hi) ?_
      simp [InsideTree, Nat.card_Ico]

theorem forest_layout (P : ℕ → ℕ → ℝ) (hd : 0 < d) :
    ∀ (ts : List ExcTree), RetainedAll d ts → ∀ (x : ℕ) (k : ExcTree → ℕ),
      HasLayout d x (bSteps ts) P (forestCost P ts k) (InsideForest ts)
  | [], _, x, _ => HasLayout.empty _ x _ _ _
  | t :: ts, hr, x, k => by
    obtain ⟨ht, _, hs⟩ := (retainedAll_cons _ _ _).mp hr
    refine HasLayout.append hd (tree_layout P hd t ht x (k t))
      (forest_layout P hd ts hs (x+t.bCount) k) ?_ ?_
    · intro i hi
      exact ⟨[], t, ts, rfl, hi⟩
    · intro i hi
      obtain ⟨l, u, r, he, hh⟩ := hi
      exact ⟨t :: l, u, r, by rw [he]; rfl, hh⟩
end

/-- Horizontal positions can be numbered from zero. Each chain then gives
one row of the layout, with its actual size and continuation length. -/
theorem seed_layout {t : ExcTree} (P : ℕ → ℕ → ℝ) (hd : 0 < d)
    (hr : Retained d t) (h : ℕ) :
    ∃ T : Finset SeedRow, SeedLayout d (Ico 0 t.bCount) T SeedRow.pos SeedRow.level ∧
      (∑ i ∈ T, P i.pos.card i.steps) = chainCost P t h := by
  obtain ⟨T, ht, _, he⟩ := tree_layout P hd t hr 0 h
  exact ⟨T, by simpa using ht, he⟩

end Caprace.ExcTree


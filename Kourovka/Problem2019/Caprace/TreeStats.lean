import Caprace.ExcTree

/-! Deterministic statistics of the ordered excursion trees. -/

namespace Caprace.ExcTree

mutual
def bCount : ExcTree → ℕ
  | .bstep _ => 1
  | .node _ ts => bSteps ts

def bSteps : List ExcTree → ℕ
  | [] => 0
  | t :: ts => t.bCount + bSteps ts
end

mutual
def nodes : ExcTree → ℕ
  | .bstep _ => 0
  | .node _ ts => nodeCount ts + 1

def nodeCount : List ExcTree → ℕ
  | [] => 0
  | t :: ts => t.nodes + nodeCount ts
end

def aCount (t : ExcTree) : ℕ := 2 * t.nodes

mutual
def height : ExcTree → ℕ
  | .bstep _ => 0
  | .node _ ts => maxHeight ts + 1

def maxHeight : List ExcTree → ℕ
  | [] => 0
  | t :: ts => max t.height (maxHeight ts)
end

/-- A child strictly taller than all the other children. Horizontal steps
have height zero, so a list consisting of them has no leader. -/
def UniqueLeader (ts : List ExcTree) : Prop :=
  ∃ (l : List ExcTree) (t : ExcTree) (r : List ExcTree),
    ts = l ++ t :: r ∧ maxHeight l < t.height ∧ maxHeight r < t.height

mutual
/-- Leaf lower bounds and strict horizontal excess in every proper subtree. -/
def Retained (d : ℕ) : ExcTree → Prop
  | .bstep _ => True
  | .node _ ts => (maxHeight ts = 0 → d ≤ bSteps ts) ∧ RetainedAll d ts

def RetainedAll (d : ℕ) : List ExcTree → Prop
  | [] => True
  | t :: ts => Retained d t ∧ t.aCount < t.bCount ∧ RetainedAll d ts
end

variable {s : Bool} {ts : List ExcTree} {t : ExcTree} {d : ℕ}

@[simp] theorem bCount_bstep (s : Bool) : (bstep s).bCount = 1 := rfl
@[simp] theorem bCount_node (s : Bool) (ts : List ExcTree) :
    (node s ts).bCount = bSteps ts := rfl
@[simp] theorem bSteps_nil : bSteps [] = 0 := rfl
@[simp] theorem bSteps_cons (t : ExcTree) (ts : List ExcTree) :
    bSteps (t :: ts) = t.bCount + bSteps ts := rfl

@[simp] theorem nodes_bstep (s : Bool) : (bstep s).nodes = 0 := rfl
@[simp] theorem nodes_node (s : Bool) (ts : List ExcTree) :
    (node s ts).nodes = nodeCount ts + 1 := rfl
@[simp] theorem nodeCount_nil : nodeCount [] = 0 := rfl
@[simp] theorem nodeCount_cons (t : ExcTree) (ts : List ExcTree) :
    nodeCount (t :: ts) = t.nodes + nodeCount ts := rfl

@[simp] theorem aCount_bstep (s : Bool) : (bstep s).aCount = 0 := rfl
@[simp] theorem aCount_node (s : Bool) (ts : List ExcTree) :
    (node s ts).aCount = 2 * (nodeCount ts + 1) := rfl

@[simp] theorem height_bstep (s : Bool) : (bstep s).height = 0 := rfl
@[simp] theorem height_node (s : Bool) (ts : List ExcTree) :
    (node s ts).height = maxHeight ts + 1 := rfl
@[simp] theorem maxHeight_nil : maxHeight [] = 0 := rfl
@[simp] theorem maxHeight_cons (t : ExcTree) (ts : List ExcTree) :
    maxHeight (t :: ts) = max t.height (maxHeight ts) := rfl

@[simp] theorem retained_bstep (d : ℕ) (s : Bool) : Retained d (bstep s) := trivial
@[simp] theorem retained_node (d : ℕ) (s : Bool) (ts : List ExcTree) :
    Retained d (node s ts) ↔ (maxHeight ts = 0 → d ≤ bSteps ts) ∧ RetainedAll d ts := Iff.rfl
@[simp] theorem retainedAll_nil (d : ℕ) : RetainedAll d [] := trivial
@[simp] theorem retainedAll_cons (d : ℕ) (t : ExcTree) (ts : List ExcTree) :
    RetainedAll d (t :: ts) ↔ Retained d t ∧ t.aCount < t.bCount ∧ RetainedAll d ts := Iff.rfl

@[simp] theorem bSteps_append (l r : List ExcTree) :
    bSteps (l ++ r) = bSteps l + bSteps r := by
  induction l <;> simp [*, Nat.add_assoc]

@[simp] theorem nodeCount_append (l r : List ExcTree) :
    nodeCount (l ++ r) = nodeCount l + nodeCount r := by
  induction l <;> simp [*, Nat.add_assoc]

@[simp] theorem maxHeight_append (l r : List ExcTree) :
    maxHeight (l ++ r) = max (maxHeight l) (maxHeight r) := by
  induction l <;> simp [*, max_assoc]

@[simp] theorem retainedAll_append (d : ℕ) (l r : List ExcTree) :
    RetainedAll d (l ++ r) ↔ RetainedAll d l ∧ RetainedAll d r := by
  induction l <;> simp [*, and_assoc]

theorem retainedAll_iff :
    RetainedAll d ts ↔ ∀ t ∈ ts, Retained d t ∧ t.aCount < t.bCount := by
  induction ts <;> simp [*, and_assoc]

theorem height_le_maxHeight (ht : t ∈ ts) : t.height ≤ maxHeight ts := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem bCount_le_bSteps (ht : t ∈ ts) : t.bCount ≤ bSteps ts := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

mutual
theorem height_le_nodes : ∀ (t : ExcTree), t.height ≤ t.nodes
  | .bstep _ => by simp
  | .node _ ts => Nat.succ_le_succ (maxHeight_le_nodeCount ts)

theorem maxHeight_le_nodeCount : ∀ (ts : List ExcTree), maxHeight ts ≤ nodeCount ts
  | [] => by simp
  | t :: ts => by
      simp only [maxHeight_cons, nodeCount_cons]
      exact max_le ((height_le_nodes t).trans (Nat.le_add_right _ _))
        ((maxHeight_le_nodeCount ts).trans (Nat.le_add_left _ _))
end

mutual
theorem bCount_eq : ∀ t : ExcTree, (t.word.map Prod.fst).count true = t.bCount
  | .bstep _ => by simp
  | .node _ ts => by simp [List.count_append, bSteps_eq ts]

theorem bSteps_eq : ∀ ts : List ExcTree, ((words ts).map Prod.fst).count true = bSteps ts
  | [] => by simp
  | t :: ts => by simp [List.count_append, bCount_eq t, bSteps_eq ts]
end

mutual
theorem aCount_eq : ∀ t : ExcTree, (t.word.map Prod.fst).count false = t.aCount
  | .bstep _ => by simp
  | .node _ ts => by
      simp [List.count_append, aSteps_eq ts]
      omega

theorem aSteps_eq : ∀ ts : List ExcTree,
    ((words ts).map Prod.fst).count false = 2 * nodeCount ts
  | [] => by simp
  | t :: ts => by
      simp [List.count_append, aCount_eq t, aSteps_eq ts, aCount, Nat.mul_add]
end

mutual
theorem length_word : ∀ t : ExcTree, t.word.length = t.aCount + t.bCount
  | .bstep _ => by simp
  | .node _ ts => by
      simp [length_words ts]
      omega

theorem length_words : ∀ ts : List ExcTree, (words ts).length = 2 * nodeCount ts + bSteps ts
  | [] => by simp
  | t :: ts => by
      simp [length_word t, length_words ts, aCount]
      omega
end

end Caprace.ExcTree


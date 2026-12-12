import Caprace.TreeSeeds

/-!
# Tree weights and continuation identities

The weight parameter h counts continuation steps assigned from above. The
ordinary weight has h = 0. A node with a unique tallest child transfers
the h steps and one more step to that child. A leaf or tie receives the
penalty belonging to a new seed.
-/

noncomputable section
namespace Caprace.ExcTree
open scoped Classical
open Filter

variable {A C γ : ℝ} {d : ℕ} {ts l r : List ExcTree} {s : Bool} {t : ExcTree}

def assignedCharge (C : ℝ) (d : ℕ) (γ : ℝ) (B h : ℕ) : ℝ :=
  penalty (seedCap C d B) γ h

/-- The top chain has h continuation steps above this tree. -/
def weightAt (A C : ℝ) (d : ℕ) (γ : ℝ) (t : ExcTree) (h : ℕ) : ℝ :=
  excursionWeight A t.bCount t.nodes (chainCost (assignedCharge C d γ) t h)

def weight (A C : ℝ) (d : ℕ) (γ : ℝ) (t : ExcTree) : ℝ :=
  weightAt A C d γ t 0

theorem weightAt_pos (A C : ℝ) (d : ℕ) (γ : ℝ) (t : ExcTree) (h : ℕ) :
    0 < weightAt A C d γ t h := excursionWeight_pos _ _ _ _

theorem weight_pos (A C : ℝ) (d : ℕ) (γ : ℝ) (t : ExcTree) :
    0 < weight A C d γ t := weightAt_pos _ _ _ _ _ _

theorem weight_nonneg (A C : ℝ) (d : ℕ) (γ : ℝ) (t : ExcTree) :
    0 ≤ weight A C d γ t := (weight_pos _ _ _ _ _).le

@[simp] theorem weightAt_zero (A C : ℝ) (d : ℕ) (γ : ℝ) (t : ExcTree) :
    weightAt A C d γ t 0 = weight A C d γ t := rfl

@[simp] theorem weight_bstep (A C : ℝ) (d : ℕ) (γ : ℝ) (s : Bool) :
    weight A C d γ (bstep s) = Real.exp (-A) := by
  simp [weight, weightAt, excursionWeight]

private theorem log_double_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2*n) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    exact Real.log_nonneg (by linarith)

@[simp] theorem assignedCharge_zero (hC : 0 ≤ C) (d : ℕ) (γ : ℝ) (B : ℕ) :
    assignedCharge C d γ B 0 = 0 := by
  apply penalty_zero
  exact mul_nonneg (mul_nonneg hC (log_double_nat_nonneg d))
    (pow_nonneg (log_double_nat_nonneg B) _)

theorem forestCost_append (P : ℕ → ℕ → ℝ) (l r : List ExcTree) (k : ExcTree → ℕ) :
    forestCost P (l ++ r) k = forestCost P l k + forestCost P r k := by
  induction l <;> simp [*, add_assoc]

private theorem forestCost_shallow (P : ℕ → ℕ → ℝ) (ts : List ExcTree)
    (H h : ℕ) (ht : maxHeight ts < H) :
    forestCost P ts (leadLength H h) = forestCost P ts (fun _ => 0) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [maxHeight_cons, max_lt_iff] at ht
    rw [forestCost_cons, forestCost_cons, ih ht.2]
    simp [leadLength, ht.1.ne]

theorem chainCost_leader (P : ℕ → ℕ → ℝ) (s : Bool) (h : ℕ)
    (hl : maxHeight l < t.height) (hr : maxHeight r < t.height) :
    chainCost P (node s (l ++ t :: r)) h =
      forestCost P l (fun _ => 0) + (chainCost P t (h+1) + forestCost P r (fun _ => 0)) := by
  have hu : UniqueLeader (l ++ t :: r) := ⟨l, t, r, rfl, hl, hr⟩
  rw [chainCost_node, ite_eq_left hu, maxHeight_append, maxHeight_cons, max_eq_left hr.le,
    max_eq_right hl.le, forestCost_append, forestCost_cons, forestCost_shallow _ _ _ _ hl,
    forestCost_shallow _ _ _ _ hr]
  simp [leadLength]

theorem product_weight (A C : ℝ) (d : ℕ) (γ : ℝ) (ts : List ExcTree) :
    (ts.map (weight A C d γ)).prod =
      excursionWeight A (bSteps ts) (nodeCount ts)
        (forestCost (assignedCharge C d γ) ts (fun _ => 0)) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, ih, bSteps_cons, nodeCount_cons, forestCost_cons,
      excursionWeight_add]
    rfl

theorem weightAt_seed (A C : ℝ) (d : ℕ) (γ : ℝ) (s : Bool) (h : ℕ)
    (hs : ¬ UniqueLeader ts) :
    weightAt A C d γ (node s ts) h =
      Real.exp (4*A) * Real.exp (-assignedCharge C d γ (bSteps ts) h) *
        (ts.map (weight A C d γ)).prod := by
  rw [weightAt, chainCost_node, ite_eq_right hs, bCount_node, nodes_node, product_weight]
  unfold excursionWeight
  rw [← Real.exp_add, ← Real.exp_add]
  push_cast
  congr 1
  ring

theorem weight_seed (hC : 0 ≤ C) (hs : ¬ UniqueLeader ts) :
    weight A C d γ (node s ts) = Real.exp (4*A) * (ts.map (weight A C d γ)).prod := by
  rw [weight, weightAt_seed _ _ _ _ _ _ hs, assignedCharge_zero hC]
  simp

theorem weightAt_seed_factor (hC : 0 ≤ C) (hs : ¬ UniqueLeader ts) (h : ℕ) :
    weightAt A C d γ (node s ts) h =
      weight A C d γ (node s ts) * Real.exp (-assignedCharge C d γ (bSteps ts) h) := by
  rw [weightAt_seed _ _ _ _ _ _ hs, weight_seed hC hs]
  ring

theorem weightAt_leader (hl : maxHeight l < t.height) (hr : maxHeight r < t.height)
    (h : ℕ) :
    weightAt A C d γ (node s (l ++ t :: r)) h =
      Real.exp (4*A) * (l.map (weight A C d γ)).prod * weightAt A C d γ t (h+1) *
        (r.map (weight A C d γ)).prod := by
  rw [weightAt, chainCost_leader _ _ _ hl hr, product_weight, product_weight, weightAt]
  simp only [bCount_node, bSteps_append, bSteps_cons, nodes_node, nodeCount_append,
    nodeCount_cons, excursionWeight]
  repeat rw [← Real.exp_add]
  push_cast
  congr 1
  ring

/-- The conditional chain bound cancels exactly the penalty on the seed. -/
theorem weightAt_seed_absorb (hC : 0 ≤ C) (hγ : 0 < γ) (hs : ¬ UniqueLeader ts)
    (h : ℕ) :
    weightAt A C d γ (node s ts) h * min 1 (Real.exp (seedCap C d (bSteps ts)) * γ^h) =
    weight A C d γ (node s ts) * γ^h := by
  rw [weightAt_seed_factor hC hs, mul_assoc, assignedCharge, penalty_absorb _ hγ]

/-- Uniform smallness of charges for all retained trees, even with an
arbitrary number of extra continuation steps assigned above the root. -/
theorem eventually_chainCost_le (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (γ : ℝ) (t : ExcTree), Retained d t → ∀ h : ℕ,
      chainCost (assignedCharge C d γ) t h ≤ t.bCount * ε := by
  filter_upwards [eventually_sum_penalty C ε hC hε, eventually_ge_atTop 1] with d he hd
  intro γ t hr h
  obtain ⟨T, hl, hc⟩ := seed_layout (assignedCharge C d γ) hd hr h
  rw [← hc]
  simpa only [Nat.card_Ico, Nat.sub_zero, assignedCharge] using he hl γ SeedRow.steps

theorem eventually_weight_ge_one (C A : ℝ) (hC : 0 ≤ C) (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ (γ : ℝ) (t : ExcTree), Retained d t →
      t.bCount ≤ t.aCount → 1 ≤ weight A C d γ t := by
  filter_upwards [eventually_chainCost_le C A hC hA] with d hd
  intro γ t hr hfail
  exact failure_weight_ge_one hA.le hfail (hd γ t hr 0)

end Caprace.ExcTree


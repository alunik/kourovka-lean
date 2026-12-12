import K1012.Base

/-! A price can be raised when its pair is in the kernel of the current digit map.
All the intermediate prices in a round are subadditive. -/
noncomputable section
namespace K1012

def floorCost (t : ℕ) : Price := fun x y => max t (x+y)

theorem floor_sub (t : ℕ) : SubPrice (floorCost t) := by
  intro x y u v
  unfold floorCost
  omega

private def stage (t : ℕ) (S : Finset (ℕ × ℕ)) : Price :=
  fun x y => max (if (x,y) ∈ S then t+1 else t) (x+y)

private theorem stage_sub {t : ℕ} (ht : 0 < t) (S : Finset (ℕ × ℕ)) :
    SubPrice (stage t S) := by
  intro x y u v
  unfold stage
  split_ifs <;> omega

private theorem stage_step (A : Tower) (i x y t : ℕ) (S : Finset (ℕ × ℕ))
    (hz : A.om i x y = 0) :
    Step A i (stage t S) (stage t (insert (x,y) S)) := by
  intro u v
  unfold stage
  by_cases h : (u,v) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp only [hz, Finset.mem_insert_self, ↓reduceIte]
    split <;> omega
  · simp only [Finset.mem_insert, or_iff_right h]
    split_ifs <;> omega

private theorem stage_finish (t : ℕ) :
    stage t (Finset.range (t+1) ×ˢ Finset.range (t+1)) = floorCost (t+1) := by
  funext x y
  simp only [stage, floorCost, Finset.mem_product, Finset.mem_range]
  split <;> omega

variable {A : Tower} {k : ℕ}

/-- The one-level compression implication, instantiated by the section and coding lemmas. -/
def Bridge (A : Tower) (k : ℕ) : Prop :=
  ∀ (i : ℕ) (p p' : Price), SubPrice p → Step A i p p' →
    Compress A (i+1) p' k → Compress A i p k

private theorem waitLevel (h : Bridge A k) (p : Price) (hp : SubPrice p)
    {i j : ℕ} (hij : i ≤ j) : Compress A j p k → Compress A i p k := by
  induction j, hij using Nat.le_induction with
  | base => exact id
  | succ j _ ih =>
    apply Function.comp ih
    exact h j p p hp (by intro x y; split <;> omega)

private theorem advance (h : Bridge A k) (i t : ℕ) (ht : 0 < t)
    (S : Finset (ℕ × ℕ)) :
    ∃ j, Compress A j (stage t S) k → Compress A i (floorCost t) k := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨i, ?_⟩
    have he : stage t ∅ = floorCost t := by funext x y; simp [stage, floorCost]
    rw [he]
    exact id
  | @insert a S _ ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨j,hj⟩ := ih
    obtain ⟨l,hjl,hz⟩ := A.hit j x y
    refine ⟨l+1, fun hc => hj (waitLevel h _ (stage_sub ht S) hjl ?_)⟩
    exact h l _ _ (stage_sub ht S) (stage_step A l x y t S hz) hc

private theorem pump (h : Bridge A k) (t : ℕ) :
    ∃ j, Compress A j (floorCost (t+1)) k → Compress A 0 (floorCost 1) k := by
  induction t with
  | zero => exact ⟨0,id⟩
  | succ t ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := advance h i (t+1) (by omega)
      (Finset.range (t+2) ×ˢ Finset.range (t+2))
    rw [stage_finish (t+1)] at hj
    exact ⟨j,fun hc => hi (hj hc)⟩

theorem schedule (h : Bridge A k) (T : ℕ)
    (last : ∀ (i : ℕ) (p : Price), A.s i = 0 → SubPrice p →
      (∀ x y, x+y ≤ p x y) → (∀ x y, T ≤ p x y) → Compress A i p k) :
    Compress A 0 (floorCost 1) k := by
  obtain ⟨i,hi⟩ := pump h T
  obtain ⟨j,hij,hj⟩ := A.reset i
  apply hi
  apply waitLevel h _ (floor_sub _) hij
  exact last j _ hj (floor_sub _) (fun _ _ => le_max_right _ _)
    (fun _ _ => le_trans (Nat.le_succ _) (le_max_left _ _))

end K1012

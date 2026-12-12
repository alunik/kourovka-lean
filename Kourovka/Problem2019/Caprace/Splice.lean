import Caprace.Forest

/-! Replacing the past of a uniformly drawn forest and conditioning on that past. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Caprace.Forest

variable {n R j k : ℕ} {D E W : Forest n R}

def splice (D : Forest n R) (j : ℕ) (W : Forest n R) : Forest n R :=
  fun i => if i.height < j then D i else W i

theorem splice_lt (D W : Forest n R) {i : Address n R} (hi : i.height < j) :
    splice D j W i = D i := ite_eq_left hi

theorem splice_ge (D W : Forest n R) {i : Address n R} (hi : j ≤ i.height) :
    splice D j W i = W i := ite_eq_right (not_lt.mpr hi)

@[simp] theorem splice_self (D : Forest n R) (j : ℕ) : splice D j D = D := by
  funext i; simp [splice]

theorem history_splice_le (D W : Forest n R) (hk : k ≤ j) :
    (splice D j W).history k = D.history k :=
  history_eq_iff.mpr (fun _ hi => splice_lt _ _ (hi.trans_le hk))

@[simp] theorem history_splice (D W : Forest n R) (j : ℕ) :
    (splice D j W).history j = D.history j := history_splice_le D W le_rfl

theorem splice_history_eq (D : Forest n R) (j : ℕ) (h : E.history k = W.history k) :
    (splice D j E).history k = (splice D j W).history k := by
  apply history_eq_iff.mpr
  intro i hi
  simp only [splice, history_eq_iff.mp h i hi]

theorem splice_splice (D E W : Forest n R) (j : ℕ) :
    splice (splice D j E) j (splice W j D) = D := by
  funext i
  by_cases h : i.height < j <;> simp [splice,h]

def swapFuture (n R j : ℕ) : Equiv.Perm (Forest n R × Forest n R) where
  toFun z := (splice z.1 j z.2,splice z.2 j z.1)
  invFun z := (splice z.1 j z.2,splice z.2 j z.1)
  left_inv z := by simp only [splice_splice]
  right_inv z := by simp only [splice_splice]

theorem splice_prob (P : Forest n R → Prop) (j : ℕ) :
    uProb P = uMean (fun D => uProb (fun W => P (splice D j W))) := by
  have h := uProb_equiv (swapFuture n R j) (fun z => P z.1)
  rw [uProb_first] at h
  rw [← h, uProb_prod]
  rfl

/-- The fresh coordinates can be redrawn after observing any event in the past. -/
theorem splice_bound (E P : Forest n R → Prop) (j : ℕ) (c : ℝ)
    (he : ∀ D W : Forest n R, D.history j = W.history j → (E D ↔ E W))
    (h : ∀ D, E D → uProb (fun W => P (splice D j W)) ≤ c) :
    uProb (fun D => E D ∧ P D) ≤ uProb E * c := by
  rw [splice_prob _ j, uProb_eq_uMean E, ← uMean_mul]
  apply uMean_mono
  intro D
  by_cases hd : E D
  · suffices uProb (fun W => E (splice D j W) ∧ P (splice D j W)) ≤ c by simpa [hd]
    exact (uProb_mono (fun _ t => t.2)).trans (h D hd)
  · have hn : ∀ W, ¬ E (splice D j W) :=
      fun W hh => hd ((he _ _ (history_splice D W j)).mp hh)
    simp [hn,hd,uProb]

end Caprace.Forest

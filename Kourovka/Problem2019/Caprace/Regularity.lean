import Caprace.Moment
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Rays with level-dependent valences and deterministic stability -/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace Caprace

abbrev Ray (w : ℕ → ℕ) (k : ℕ) := (i : Fin k) → Fin (w i.val)

namespace Ray

variable {w : ℕ → ℕ} {k t : ℕ}

theorem card (w : ℕ → ℕ) (k : ℕ) :
    Fintype.card (Ray w k) = ∏ i : Fin k, w i.val := by
  simp [Ray, Fintype.card_pi]

def split (w : ℕ → ℕ) (t h : ℕ) :
    Ray w (t + h) ≃ Ray w t × Ray (fun i => w (t + i)) h where
  toFun x := (fun i => x (Fin.castAdd h i), fun i => x (Fin.natAdd t i))
  invFun p := Fin.addCases (motive := fun i => Fin (w i.val)) p.1 p.2
  left_inv x := by
    funext i
    induction i using Fin.addCases with
    | left i => exact Fin.addCases_left i
    | right i => exact Fin.addCases_right i
  right_inv p := by
    apply Prod.ext
    · funext i
      exact Fin.addCases_left (m := t) (n := h) (motive := fun i => Fin (w i.val))
        (left := p.1) (right := p.2) i
    · funext i
      exact Fin.addCases_right (m := t) (n := h) (motive := fun i => Fin (w i.val))
        (left := p.1) (right := p.2) i

theorem card_lower {q : ℝ} (hq : 0 ≤ q) (hw : ∀ i < k, q ≤ (w i : ℝ)) :
    q ^ k ≤ (Fintype.card (Ray w k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fintype.card_congr (split w k 1), Fintype.card_prod, Nat.cast_mul, pow_succ]
    apply mul_le_mul (ih fun i hi => hw i (by omega)) _ hq (by positivity)
    simpa [card] using hw k (Nat.lt_succ_self k)

/-- Relative positions along a trajectory preserve and reflect every prefix. -/
def TreePerm (e : Equiv.Perm (Ray w k)) : Prop :=
  ∀ (x y : Ray w k) (i : Fin k), (∀ j ≤ i, x j = y j) ↔ ∀ j ≤ i, e x j = e y j

theorem TreePerm.refl : TreePerm (Equiv.refl (Ray w k)) := fun _ _ _ => Iff.rfl

theorem TreePerm.trans {e f : Equiv.Perm (Ray w k)} (he : TreePerm e) (hf : TreePerm f) :
    TreePerm (e.trans f) := fun x y i => (he x y i).trans (hf (e x) (e y) i)

theorem TreePerm.symm {e : Equiv.Perm (Ray w k)} (he : TreePerm e) :
    TreePerm e.symm := by
  intro x y i
  simpa using (he (e.symm x) (e.symm y) i).symm

def OnePrefix (t : ℕ) (E : Ray w k → Prop) : Prop :=
  ∀ x y, E x → E y → ∀ i, i.val < t → x i = y i

/-- The next value of a prescribed target is determined before reading the
current input digit. The natural-valued target allows for differing valences. -/
def Predictable (v : Ray w k → Fin k → ℕ) : Prop :=
  ∀ (x y : Ray w k) (i : Fin k), (∀ j < i, x j = y j) → v x i = v y i

theorem onePrefix_of_predictable {E : Ray w k → Prop} {v : Ray w k → Fin k → ℕ}
    {e : Equiv.Perm (Ray w k)} (he : TreePerm e) (hv : Predictable v)
    (h : ∀ x, E x → ∀ i : Fin k, i.val < t → (e x i).val = v x i) : OnePrefix t E := by
  intro x y hx hy i
  induction i using (wellFounded_lt (α := Fin k)).induction with
  | h i ih =>
    intro hit
    apply ((he x y i).mpr _) i le_rfl
    intro j hji
    have hjt : j.val < t := lt_of_le_of_lt hji hit
    apply Fin.ext
    rw [h x hx j hjt, h y hy j hjt]
    apply hv
    intro l hlj
    have hli : l < i := lt_of_lt_of_le hlj hji
    exact ih l hli (lt_trans hli hit)


theorem OnePrefix.prob {E : Ray w k → Prop} (hE : OnePrefix t E) (ht : t ≤ k)
    {q : ℝ} (hq : 0 < q) (hw : ∀ i < t, q ≤ (w i : ℝ)) :
    uProb E ≤ (q⁻¹) ^ t := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le ht
  by_cases hx : ∃ x, E x
  · obtain ⟨x, hx⟩ := hx
    let e := split w t h
    let _ : Nonempty (Ray (fun i => w (t+i)) h) := ⟨(e x).2⟩
    have hp := card_lower hq.le hw
    calc
      uProb E ≤ uProb (fun y => (e y).1 = (e x).1) := by
        apply uProb_mono
        intro y hy
        funext i
        exact hE y x hy hx (Fin.castAdd h i) i.isLt
      _ = uProb (fun z : Ray w t × Ray (fun i => w (t+i)) h => z.1 = (e x).1) :=
        uProb_equiv e (fun z => z.1 = (e x).1)
      _ = uProb (fun y => y = (e x).1) := uProb_first (fun y => y = (e x).1)
      _ = (Fintype.card (Ray w t) : ℝ)⁻¹ := by
        unfold uProb
        rw [Finset.sum_eq_single (e x).1]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      _ ≤ _ := by
        rw [inv_pow]
        exact (inv_le_inv₀ ((pow_pos hq t).trans_le hp) (pow_pos hq t)).mpr hp
  · have hz : uProb E = 0 := by
      simp [uProb, show ∀ x, ¬ E x from fun x h => hx ⟨x, h⟩]
    rw [hz]
    positivity

/-- A fixed initial address followed by a lagged position in the same probe. -/
def delayed (p : ℕ → ℕ) (e : Equiv.Perm (Ray w k)) (lag : ℕ)
    (x : Ray w k) (i : Fin k) : ℕ :=
  if lag ≤ i.val then (e x ⟨i.val - lag, by omega⟩).val else p i.val

theorem delayed_predictable {e : Equiv.Perm (Ray w k)} (he : TreePerm e)
    (p : ℕ → ℕ) {lag : ℕ} (hl : 0 < lag) : Predictable (delayed p e lag) := by
  intro x y i h
  unfold delayed
  split
  · rename_i hlag
    let j : Fin k := ⟨i.val - lag, by omega⟩
    have hji : j < i := by
      show i.val - lag < i.val
      omega
    exact congrArg Fin.val (((he x y j).mp (fun l hl => h l (lt_of_le_of_lt hl hji))) j le_rfl)
  · rfl

theorem onePrefix_of_delayed {E : Ray w k → Prop} {e f : Equiv.Perm (Ray w k)}
    (he : TreePerm e) (hf : TreePerm f) (p : ℕ → ℕ) {lag : ℕ} (hl : 0 < lag)
    (h : ∀ x, E x → ∀ i : Fin k, i.val < t → (e x i).val = delayed p f lag x i) :
    OnePrefix t E :=
  onePrefix_of_predictable he (delayed_predictable hf p hl) h


theorem onePrefix_of_fixed {E : Ray w k → Prop} {e : Equiv.Perm (Ray w k)}
    (he : TreePerm e) (p : ℕ → ℕ)
    (h : ∀ x, E x → ∀ i : Fin k, i.val < t → (e x i).val = p i.val) :
    OnePrefix t E :=
  onePrefix_of_predictable (v := fun _ i => p i.val) he (fun _ _ _ _ => rfl) h

theorem cover_prob {ι : Type*} [Fintype ι] (H : ι → Ray w k → Prop) {E : Ray w k → Prop}
    (hcover : ∀ x, E x → ∃ i, H i x) (hH : ∀ i, OnePrefix t (H i)) (ht : t ≤ k)
    {q : ℝ} (hq : 0 < q) (hw : ∀ i < t, q ≤ (w i : ℝ)) :
    uProb E ≤ (Fintype.card ι : ℝ) * (q⁻¹) ^ t := by
  refine le_trans ?_ (show (∑ _ : ι, (q⁻¹) ^ t) ≤ _ from le_of_eq (by simp))
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => (hH i).prob ht hq hw))
  refine le_trans ?_ (uProb_biUnion_le univ H)
  apply uProb_mono
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  exact ⟨i, mem_univ _, hi⟩

/-- Each ordered pair of letter occurrences contributes at most one label
collision per older probe. The extra index represents reuse inside this probe. -/
theorem stale_prob {m n : ℕ}
    (H : Option (Fin m) × Fin n × Fin n → Ray w k → Prop) {E : Ray w k → Prop}
    (hcover : ∀ x, E x → ∃ i, H i x) (hH : ∀ i, OnePrefix t (H i)) (ht : t ≤ k)
    {q : ℝ} (hq : 0 < q) (hw : ∀ i < t, q ≤ (w i : ℝ)) :
    uProb E ≤ ((m : ℝ) + 1) * n ^ 2 * (q⁻¹) ^ t := by
  simpa [Fintype.card_option, Fintype.card_prod, sq] using cover_prob H hcover hH ht hq hw

end Ray

theorem sparse_tail_sum {q : ℝ} (hq : 2 ≤ q) (l k : ℕ) :
    (∑ t ∈ Ico l k, (q⁻¹) ^ t) ≤ 2 * (q⁻¹) ^ l := by
  have hq0 : 0 < q := by linarith
  have hq2 : q⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hq0 (by norm_num)).mpr hq
  have h : ∑ t ∈ range (k-l), (q⁻¹) ^ t ≤ 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - q⁻¹ by linarith)
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg (inv_nonneg.mpr hq0.le) (k-l)]
  rw [Finset.sum_Ico_eq_sum_range, mul_comm (2 : ℝ)]
  simp_rw [pow_add, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem sparse_floor {q β : ℝ} (hq : 2 ≤ q) (ha : q⁻¹ ≤ β) (hb : β ≤ 1) (k : ℕ) :
    (q⁻¹) ^ (k/2) ≤ Real.sqrt q * Real.sqrt β ^ k := by
  have hq0 : 0 < q := by linarith
  have h1 : Real.sqrt q * Real.sqrt (q⁻¹) = 1 := by
    rw [Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos_of_pos hq0).ne']
  calc
    _ = Real.sqrt q * Real.sqrt (q⁻¹) ^ (2 * (k/2) + 1) := by
      rw [pow_succ', pow_mul, Real.sq_sqrt (by positivity), ← mul_assoc, h1, one_mul]
    _ ≤ Real.sqrt q * Real.sqrt (q⁻¹) ^ k := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      apply pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (ha.trans hb))
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ha) k) (Real.sqrt_nonneg _)

theorem sparse_ceil {β : ℝ} (h0 : 0 ≤ β) (hb : β ≤ 1) (k : ℕ) :
    β ^ (k - k/2) ≤ Real.sqrt β ^ k := by
  calc
    _ = Real.sqrt β ^ (2 * (k - k/2)) := by rw [pow_mul, Real.sq_sqrt h0]
    _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hb) (by omega)


namespace Ray

variable {w : ℕ → ℕ} {k t : ℕ}

/-- The cut after any allowed prefix length, even if the total length is
presented as a single number. -/
def splitAt (w : ℕ → ℕ) (ht : t ≤ k) :
    Ray w k ≃ Ray w t × Ray (fun i => w (t+i)) (k-t) :=
  (Equiv.cast (congrArg (Ray w) (Nat.add_sub_of_le ht).symm)).trans (split w t (k-t))

theorem uProb_suffix_le (H : Ray w k → Prop) (ht : t ≤ k) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p, uProb (fun y => H ((splitAt w ht).symm (p,y))) ≤ b) :
    uProb H ≤ b := by
  rw [← uProb_equiv (splitAt w ht).symm, uProb_prod]
  refine le_trans (uMean_mono h) ?_
  by_cases hx : Nonempty (Ray w t)
  · exact (uMean_const _).le
  · let _ := not_nonempty_iff.mp hx
    simpa [uMean] using hb

/-- Deterministic stability under a sparse set of edits. The hybrid uses the
edited prefix and the original suffix. At every relative level each of the n
letters can reach at most one changed address. The hit event for this address
has a unique input prefix. -/
theorem sparse_change {n : ℕ} {q β R : ℝ}
    (hq : 2 ≤ q) (hw : ∀ i < k, q ≤ (w i : ℝ)) (ha : q⁻¹ ≤ β) (hb : β ≤ 1) (hR : 0 ≤ R)
    (edited hybrid : Ray w k → Prop) (hit : ℕ → Fin n → Ray w k → Prop)
    (hsuffix : ∀ p, uProb (fun y =>
      hybrid ((splitAt w (Nat.div_le_self k 2)).symm (p,y))) ≤ R * β ^ (k-k/2))
    (hdiff : ∀ x, edited x → ¬ hybrid x → ∃ t ∈ Ico (k/2) k, ∃ i, hit t i x)
    (hsparse : ∀ t ∈ Ico (k/2) k, ∀ i, OnePrefix t (hit t i)) :
    uProb edited ≤ (R + 2 * n * Real.sqrt q) * Real.sqrt β ^ k := by
  have hq0 : 0 < q := by linarith
  have hβ : 0 ≤ β := (inv_nonneg.mpr hq0.le).trans ha
  let S (t : ℕ) (x : Ray w k) := ∃ i, hit t i x
  have hS : ∀ t ∈ Ico (k/2) k, uProb (S t) ≤ (n : ℝ) * (q⁻¹) ^ t := by
    intro t ht
    have htk := (mem_Ico.mp ht).2
    simpa using cover_prob (hit t) (E := S t) (fun _ h => h) (hsparse t ht)
      htk.le hq0 (fun i hi => hw i (lt_trans hi htk))
  calc
    uProb edited ≤ uProb hybrid + uProb (fun x => ∃ t ∈ Ico (k/2) k, S t x) := by
      refine le_trans ?_ (uProb_union_le _ _)
      exact uProb_mono fun x hx => or_iff_not_imp_left.mpr (hdiff x hx)
    _ ≤ R * β ^ (k-k/2) + ∑ t ∈ Ico (k/2) k, (n : ℝ) * (q⁻¹) ^ t := by
      exact add_le_add (uProb_suffix_le _ _ (by positivity) hsuffix)
        ((uProb_biUnion_le _ S).trans (Finset.sum_le_sum hS))
    _ ≤ R * Real.sqrt β ^ k + (n : ℝ) * (2 * (Real.sqrt q * Real.sqrt β ^ k)) := by
      rw [← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left (sparse_ceil hβ hb k) hR)
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (sparse_tail_sum hq (k/2) k).trans
        (mul_le_mul_of_nonneg_left (sparse_floor hq ha hb k) (by norm_num))
    _ = _ := by ring

end Ray


section Union

variable {Ω : Type*} [Fintype Ω]

/-- The finite-radius probability budget for the simultaneous regularity tests.
A type of possible tests may include unused or invalid entries. -/
theorem uProb_regular_union (T : ℕ → Type*) [∀ N, Fintype (T N)]
    (bad : ∀ N, T N → Ω → Prop) (L : ℕ) {d : ℝ} (hd : 2 ≤ d)
    (hcard : ∀ N ∈ Ico 1 L, (Fintype.card (T N) : ℝ) ≤ d ^ (20*N^2))
    (htest : ∀ N ∈ Ico 1 L, ∀ i, uProb (bad N i) ≤ (d⁻¹) ^ (64*N^2)) :
    uProb (fun ω => ∃ N ∈ Ico 1 L, ∃ i, bad N i ω) ≤ (d⁻¹) ^ 10 := by
  have hd0 : 0 < d := by linarith
  let P (N : ℕ) (ω : Ω) := ∃ i, bad N i ω
  have hN : ∀ N ∈ Ico 1 L, uProb (P N) ≤ (d⁻¹) ^ 10 * (d⁻¹) ^ N := by
    intro N h
    have hn := (mem_Ico.mp h).1
    calc
      uProb (P N) ≤ ∑ i, uProb (bad N i) := by
        simpa [P] using uProb_biUnion_le univ (bad N)
      _ ≤ ∑ _ : T N, (d⁻¹) ^ (64*N^2) :=
        Finset.sum_le_sum fun i _ => htest N h i
      _ = (Fintype.card (T N) : ℝ) * (d⁻¹) ^ (64*N^2) := by simp
      _ ≤ d ^ (20*N^2) * (d⁻¹) ^ (64*N^2) :=
        mul_le_mul_of_nonneg_right (hcard N h) (by positivity)
      _ = (d⁻¹) ^ (44*N^2) := by
        rw [show 64*N^2 = 20*N^2 + 44*N^2 by omega, pow_add, ← mul_assoc,
          ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
      _ ≤ _ := by
        rw [← pow_add]
        apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
        have he : N ≤ N^2 := by simpa [sq] using Nat.mul_le_mul_left N hn
        omega
  calc
    _ ≤ ∑ N ∈ Ico 1 L, uProb (P N) := uProb_biUnion_le _ P
    _ ≤ ∑ N ∈ Ico 1 L, (d⁻¹) ^ 10 * (d⁻¹) ^ N := Finset.sum_le_sum hN
    _ ≤ (d⁻¹) ^ 10 * 1 := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sparse_tail_sum hd 1 L).trans ?_
      rw [pow_one]
      simpa [hd0.ne'] using mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hd0.le)
    _ = _ := mul_one _

end Union


end Caprace

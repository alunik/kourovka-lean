import Caprace.Forest
import Caprace.Tower
import Caprace.Rates

/-!
# Trajectories of a word in the finite random forest

The sequence σ specifies the type at every relative level. In particular
σ 0 is the original type. The width changes with the transition. The
functions in this file use the Tower convention, so true means inverse.
-/

noncomputable section
open scoped Classical
open Finset

namespace Caprace.Probe
open Schreier

variable {n R t k : ℕ} {w : ℕ → ℕ} {ι : Type*}

def trunc (h : t ≤ k) (x : Ray w k) : Ray w t :=
  fun i => x ⟨i.val,lt_of_lt_of_le i.isLt h⟩

@[simp] theorem trunc_trunc {u : ℕ} (h : u ≤ t) (h' : t ≤ k) (x : Ray w k) :
    trunc h (trunc h' x) = trunc (h.trans h') x := rfl

@[simp] theorem trunc_self (x : Ray w k) : trunc le_rfl x = x := rfl

theorem tower_digit (g : TowerSample ι w k) (a : ι) (x : Ray w k) (i : Fin k) :
    independentAction ι w k g a x i = g i (a,trunc i.isLt.le x) (x i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [independentAction, towerRaySnoc, Equiv.permCongr_apply, Equiv.trans_apply,
        Equiv.prodComm_apply, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
      rfl
    | cast i =>
      simp only [independentAction, towerRaySnoc, Equiv.permCongr_apply, Equiv.trans_apply,
        Equiv.prodComm_apply, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc]
      exact ih ((towerSampleSnoc ι w k).symm g).1 (trunc (Nat.le_succ _) x) i

def size (n : ℕ) (s t : Bool) : ℕ := if s = t then n+1 else n
abbrev width (n : ℕ) (σ : ℕ → Bool) (j : ℕ) := size n (σ j) (σ (j+1))

def coord (n : ℕ) (s t : Bool) : ForestValue n ≃
    Equiv.Perm (Fin (size n s t)) × Equiv.Perm (Fin (if s=t then n else n+1)) := by
  cases s <;> cases t
  · exact Equiv.refl _
  · exact Equiv.prodComm _ _
  · exact Equiv.prodComm _ _
  · exact Equiv.refl _

def extend {s : Bool} (t : Bool) (y : Letter n s) (i : Fin (size n s t)) : Letter n t :=
  if h : s = t then .child t y (Fin.cast (ite_eq_left h) i) (Or.inl h)
  else .child t y (Fin.cast (ite_eq_right h) i).succ (Or.inr (Fin.succ_ne_zero _))

@[simp] theorem height_extend {s t : Bool} (y : Letter n s) (i : Fin (size n s t)) :
    (extend t y i).height = y.height + 1 := by
  unfold extend
  split <;> rfl

theorem extend_inj {s t : Bool} (x y : Letter n s) (i j : Fin (size n s t)) :
    extend t x i = extend t y j ↔ x = y ∧ i = j := by
  by_cases h : s=t <;> simp [extend, h, Fin.ext_iff] <;> intro <;> rfl

def branch (σ : ℕ → Bool) (y : Letter n (σ 0)) :
    (t : ℕ) → Ray (width n σ) t → Letter n (σ t)
  | 0, _ => y
  | t+1, x => extend (σ (t+1)) (branch σ y t (trunc (Nat.le_succ t) x)) (x (Fin.last t))

@[simp] theorem branch_height (σ : ℕ → Bool) (y : Letter n (σ 0))
    (x : Ray (width n σ) t) : (branch σ y t x).height = y.height + t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [branch, height_extend, ih, Nat.add_assoc]

theorem branch_inj (σ : ℕ → Bool) (y z : Letter n (σ 0)) (x u : Ray (width n σ) t) :
    branch σ y t x = branch σ z t u ↔ y = z ∧ x = u := by
  induction t with
  | zero => simp [branch, Subsingleton.elim x u]
  | succ t ih =>
    rw [branch, branch, extend_inj, ih]
    constructor
    · rintro ⟨⟨hyz, he⟩, hl⟩
      refine ⟨hyz, ?_⟩
      funext i
      induction i using Fin.lastCases with
      | last => exact hl
      | cast j => exact congrFun he j
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl,rfl⟩,rfl⟩

def value (D : Forest n R) (s : Bool) {t : Bool} (x : Letter n t) : ForestValue n :=
  if h : x.height ≤ R then D ⟨s,t,x,h⟩ else 1

def table (σ : ℕ → Bool) (D : Forest n R) (k : ℕ) :
    TowerSample (Letter n (σ 0)) (width n σ) k :=
  fun i z => (coord n (σ i.val) (σ (i.val+1))
    (value D (σ (i.val+1)) (branch σ z.1 i.val z.2))).1

def action (σ : ℕ → Bool) (D : Forest n R) (k : ℕ) :
    Letter n (σ 0) → Equiv.Perm (Ray (width n σ) k) :=
  independentAction _ _ _ (table σ D k)

theorem action_digit (σ : ℕ → Bool) (D : Forest n R) (y : Letter n (σ 0))
    (x : Ray (width n σ) k) (i : Fin k) :
    action σ D k y x i = table σ D k i (y,trunc i.isLt.le x) (x i) :=
  tower_digit _ _ _ _

theorem action_trunc (σ : ℕ → Bool) (D : Forest n R) (y : Letter n (σ 0))
    (h : t ≤ k) (x : Ray (width n σ) k) :
    trunc h (action σ D k y x) = action σ D t y (trunc h x) := by
  funext i
  change action σ D k y x ⟨i.val,_⟩ = _
  rw [action_digit, action_digit]
  rfl


theorem action_tree (σ : ℕ → Bool) (D : Forest n R) (y : Letter n (σ 0)) :
    Ray.TreePerm (action σ D k y) := by
  intro x z i
  have hi : i.val+1 ≤ k := i.isLt
  have he (u v : Ray (width n σ) k) :
      (∀ j ≤ i, u j = v j) ↔ trunc hi u = trunc hi v := by
    constructor
    · intro h
      funext j
      exact h ⟨j.val,by omega⟩ (show j.val ≤ i.val by omega)
    · intro h j hj
      exact congrFun h ⟨j.val,by omega⟩
  rw [he, he, action_trunc, action_trunc, Equiv.apply_eq_iff_eq]

theorem action_trunc_inv (σ : ℕ → Bool) (D : Forest n R) (y : Letter n (σ 0))
    (h : t ≤ k) (x : Ray (width n σ) k) :
    trunc h ((action σ D k y).symm x) = (action σ D t y).symm (trunc h x) := by
  apply (action σ D t y).eq_symm_apply.mpr
  rw [← action_trunc, Equiv.apply_symm_apply]

theorem read_trunc (σ : ℕ → Bool) (D : Forest n R) (u : List (Signed (Letter n (σ 0))))
    (h : t ≤ k) (x : Ray (width n σ) k) :
    trunc h (readPerm (action σ D k) u x) = readPerm (action σ D t) u (trunc h x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨y,b⟩ := a
    rw [readPerm, readPerm, Equiv.trans_apply, Equiv.trans_apply, ih]
    cases b
    · rw [show oracle false = (id : Equiv.Perm (Ray (width n σ) k) → _) from rfl,
        id_eq, action_trunc]
      rfl
    · simp only [oracle, ↓reduceIte, action_trunc_inv]

theorem read_tree (σ : ℕ → Bool) (D : Forest n R) (u : List (Signed (Letter n (σ 0)))) :
    Ray.TreePerm (readPerm (action σ D k) u) := by
  induction u with
  | nil => exact Ray.TreePerm.refl
  | cons a u ih =>
    obtain ⟨y,b⟩ := a
    cases b
    · exact (action_tree σ D y).trans ih
    · exact (action_tree σ D y).symm.trans ih

theorem digit_extend_old {s t : Bool} {j : ℕ} (y : Letter n s)
    (i : Fin (size n s t)) (h : j < y.height) :
    (extend t y i).digit j = y.digit j := by
  unfold extend
  split <;> simp [Letter.digit, h.ne]

theorem digit_extend_top {s t : Bool} (y : Letter n s) (i : Fin (size n s t)) :
    (extend t y i).digit y.height = i.val := by
  by_cases h : s = t <;> simp [extend, h, Letter.digit] <;> rfl

theorem branch_old (σ : ℕ → Bool) (y : Letter n (σ 0)) (x : Ray (width n σ) t)
    (j : ℕ) (hj : j < y.height) : (branch σ y t x).digit j = y.digit j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [branch, digit_extend_old, ih]
    rw [branch_height]
    omega

theorem branch_digit (σ : ℕ → Bool) (y : Letter n (σ 0)) (x : Ray (width n σ) t)
    (i : Fin t) : (branch σ y t x).digit (y.height + i.val) = (x i).val := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rw [branch]
    induction i using Fin.lastCases with
    | last =>
      have ht := digit_extend_top (branch σ y t (trunc (Nat.le_succ t) x)) (t := σ (t+1))
        (x (Fin.last t))
      rw [branch_height] at ht
      exact ht
    | cast i =>
      rw [digit_extend_old]
      · exact ih _ i
      · rw [branch_height]
        exact Nat.add_lt_add_left i.isLt _

/-- The positive input path attached to any one occurrence. -/
def path (σ : ℕ → Bool) (y : Letter n (σ 0)) (hy : y.height + k ≤ R+1)
    (e : Equiv.Perm (Ray (width n σ) k)) (he : Ray.TreePerm e) :
    ProbePath n R (width n σ) k where
  height := y.height
  initial := y.digit
  position := e
  tree := he
  addr i x := ⟨σ (i.val+1), σ i.val, branch σ y i.val (trunc i.isLt.le (e x)),
    by rw [branch_height]; omega⟩
  level i x := branch_height σ y _
  prior i x j h := branch_old σ y _ j h
  along i x j h := branch_digit σ y (trunc i.isLt.le (e x)) ⟨j.val,h⟩


def suffix (h : t ≤ k) (x : Ray w k) : Ray (fun i => w (t+i)) (k-t) :=
  fun i => x ⟨t + i.val,by omega⟩

/-- Simultaneous finite-radius regularity for all reduced pure words. -/
def Regular (D : Forest n R) (L : ℕ) : Prop :=
  ∀ N, 1 ≤ N → N ≤ L → ∀ (σ : ℕ → Bool) (k : ℕ), k ≤ N →
    ∀ word : List (Signed (Letter n (σ 0))), Red word → word ≠ [] → word.length ≤ N →
      (∀ z ∈ word, z.1.height + k ≤ N+1) → (∀ z ∈ word, z.1.height + k ≤ R+1) →
      uProb (fun x => readPerm (action σ D k) word x = x) ≤
        Rates.R (n+1) N * Rates.β (n+1) ^ k

def regular (n R L : ℕ) : Finset (Forest n R) := univ.filter (fun D => Regular D L)

@[simp] theorem mem_regular {D : Forest n R} {L : ℕ} :
    D ∈ regular n R L ↔ Regular D L := by simp [regular]

end Caprace.Probe

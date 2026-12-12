import Caprace.Probe
import Caprace.Rates

/-!
# Stability of regularity under one changed address at each depth

We first take a section at an arbitrary prescribed input prefix. The
remaining word consists of actual descendant letters in the forest. For
the second cut, a hybrid traversal uses the edited forest on the first
half and the regular forest on the remainder. Each encounter with a
changed address fixes an entire prefix of the input ray.
-/

noncomputable section
open scoped Classical
open Finset
namespace Caprace.Probe
open Schreier

variable {n R L N t k : ℕ} {w : ℕ → ℕ} {D E : Forest n R}

/-- Concatenation of a prefix and a ray in the subtree below that prefix. -/
def join (x : Ray w t) (y : Ray (fun i => w (t+i)) k) : Ray w (t+k) :=
  (Ray.split w t k).symm (x,y)

@[simp] theorem join_left (x : Ray w t) (y : Ray (fun i => w (t+i)) k) (i : Fin t) :
    join x y (Fin.castAdd k i) = x i :=
  Fin.addCases_left (m := t) (n := k) (motive := fun i => Fin (w i.val))
    (left := x) (right := y) i

@[simp] theorem join_right (x : Ray w t) (y : Ray (fun i => w (t+i)) k) (i : Fin k) :
    join x y (Fin.natAdd t i) = y i :=
  Fin.addCases_right (m := t) (n := k) (motive := fun i => Fin (w i.val))
    (left := x) (right := y) i

theorem join_eq_iff {x x' : Ray w t} {y y' : Ray (fun i => w (t+i)) k} :
    join x y = join x' y' ↔ x = x' ∧ y = y' := by
  simp only [join, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

@[simp] theorem trunc_join_left (x : Ray w t) (y : Ray (fun i => w (t+i)) k) :
    trunc (Nat.le_add_right t k) (join x y) = x := by
  funext i
  exact join_left x y i

theorem trunc_join {r : ℕ} (h : r ≤ k) (x : Ray w t)
    (y : Ray (fun i => w (t+i)) k) :
    trunc (Nat.add_le_add_left h t) (join x y) = join x (trunc h y) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [join_left]
    exact join_left x y i
  | right i =>
    rw [join_right]
    exact join_right x y ⟨i.val, lt_of_lt_of_le i.isLt h⟩

abbrev shift (σ : ℕ → Bool) (t : ℕ) : ℕ → Bool := fun i => σ (t+i)

theorem branch_join (σ : ℕ → Bool) (a : Letter n (σ 0))
    (x : Ray (width n σ) t) (y : Ray (fun i => width n σ (t+i)) k) :
    branch σ a (t+k) (join x y) = branch (shift σ t) (branch σ a t x) k y := by
  induction k with
  | zero =>
    have he : join x y = x := trunc_join_left x y
    rw [he]
    rfl
  | succ k ih =>
    change branch σ a (t+k+1) (join (t := t) (k := k+1) x y) = _
    rw [branch, branch]
    have he := trunc_join (Nat.le_succ k) x y
    rw [he, ih]
    have hd : join x y (Fin.last (t+k)) = y (Fin.last k) :=
      join_right x y (Fin.last k)
    rw [hd]
    rfl

/-- The residual word after a prefix has been read. For an inverse letter
the branch index is the output in the direction of traversal. -/
def residual (σ : ℕ → Bool) (E : Forest n R) (t : ℕ) :
    Ray (width n σ) t → List (Signed (Letter n (σ 0))) →
      List (Signed (Letter n (shift σ t 0)))
  | _, [] => []
  | x, (a,b) :: u =>
    (branch σ a t (source b (action σ E t a) x), b) ::
      residual σ E t (oracle b (action σ E t a) x) u

@[simp] theorem residual_length (σ : ℕ → Bool) (E : Forest n R) (x : Ray (width n σ) t)
    (u : List (Signed (Letter n (σ 0)))) :
    (residual σ E t x u).length = u.length := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => obtain ⟨a,b⟩ := a; simp [residual, ih]

theorem residual_ne_nil (σ : ℕ → Bool) (E : Forest n R) (x : Ray (width n σ) t)
    {u : List (Signed (Letter n (σ 0)))} (hu : u ≠ []) :
    residual σ E t x u ≠ [] := by
  intro he
  exact hu (List.length_eq_zero_iff.mp (by rw [← residual_length σ E x, he]; rfl))

theorem residual_red (σ : ℕ → Bool) (E : Forest n R) (x : Ray (width n σ) t)
    {u : List (Signed (Letter n (σ 0)))} (hu : Red u) :
    Red (residual σ E t x u) := by
  induction u generalizing x with
  | nil => exact List.IsChain.nil
  | cons a u ih =>
    obtain ⟨a,b⟩ := a
    cases u with
    | nil => exact List.IsChain.singleton _
    | cons z u =>
      obtain ⟨c,e⟩ := z
      obtain ⟨hs, ht⟩ := List.isChain_cons_cons.mp hu
      rw [residual, residual]
      refine List.isChain_cons_cons.mpr ⟨?_, ih _ ht⟩
      intro he
      exact hs ((branch_inj σ _ _ _ _).mp he).1

theorem residual_depth (σ : ℕ → Bool) (E : Forest n R) (x : Ray (width n σ) t)
    {u : List (Signed (Letter n (σ 0)))} {m : ℕ}
    (hu : ∀ z ∈ u, z.1.height + (t+k) ≤ m) :
    ∀ z ∈ residual σ E t x u, z.1.height + k ≤ m := by
  induction u generalizing x with
  | nil => simp [residual]
  | cons a u ih =>
    obtain ⟨a,b⟩ := a
    rw [residual]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp only [branch_height, Nat.add_assoc]
      exact hu _ List.mem_cons_self
    · exact ih _ (fun z h => hu z (List.mem_cons_of_mem _ h)) z hz

/-- Has the specified address changed at digit i of the positive input? -/
def changed (σ : ℕ → Bool) (D E : Forest n R) (i : Fin k)
    (a : Letter n (σ 0)) (x : Ray (width n σ) k) : Prop :=
  value D (σ (i.val+1)) (branch σ a i.val (trunc i.isLt.le x)) ≠
    value E (σ (i.val+1)) (branch σ a i.val (trunc i.isLt.le x))

/-- One changed address at a depth gives at most one prefix. -/
theorem changed_one (σ : ℕ → Bool) (hsp : Forest.Sparse D E) (i : Fin k)
    (a : Letter n (σ 0)) : Ray.OnePrefix i.val (changed σ D E i a) := by
  intro x y hx hy j hj
  by_cases h : a.height + i.val ≤ R
  · have h₁ : (branch σ a i.val (trunc i.isLt.le x)).height ≤ R := by simpa using h
    have h₂ : (branch σ a i.val (trunc i.isLt.le y)).height ≤ R := by simpa using h
    simp only [changed, value, dite_eq_left h₁] at hx
    simp only [changed, value, dite_eq_left h₂] at hy
    have eq := hsp _ _ hx hy (by simp [Address.height])
    have he := congrArg (fun z : Address n R => z.y.digit (a.height+j.val)) eq
    have h₃ := branch_digit σ a (trunc i.isLt.le x) ⟨j.val,hj⟩
    have h₄ := branch_digit σ a (trunc i.isLt.le y) ⟨j.val,hj⟩
    exact Fin.ext (h₃.symm.trans (he.trans h₄))
  · exact (hx (by simp [value, h])).elim

/-- A trajectory touches an edited permutation at occurrence j of its word. -/
def touch (σ : ℕ → Bool) (D E : Forest n R) (i : Fin k) :
    Ray (width n σ) k → List (Signed (Letter n (σ 0))) → ℕ → Prop
  | _, [], _ => False
  | x, (a,b) :: _, 0 => changed σ D E i a (source b (action σ E k a) x)
  | x, (a,b) :: u, j+1 => touch σ D E i (oracle b (action σ E k a) x) u j

private theorem preimage_one {e : Equiv.Perm (Ray w k)} (he : Ray.TreePerm e)
    {H : Ray w k → Prop} (hh : Ray.OnePrefix t H) :
    Ray.OnePrefix t (fun x => H (e x)) := by
  intro x y hx hy i hi
  exact ((he x y i).mpr (fun j hj => hh _ _ hx hy j (lt_of_le_of_lt hj hi))) i le_rfl

theorem touch_one (σ : ℕ → Bool) (hsp : Forest.Sparse D E) (i : Fin k)
    (u : List (Signed (Letter n (σ 0)))) (j : ℕ) :
    Ray.OnePrefix i.val (fun x => touch σ D E i x u j) := by
  induction u generalizing j with
  | nil => intro x y hx; exact False.elim hx
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    cases j with
    | zero =>
      cases b
      · exact changed_one σ hsp i a
      · exact preimage_one (action_tree σ E a).symm (changed_one σ hsp i a)
    | succ j =>
      cases b
      · exact preimage_one (action_tree σ E a) (ih j)
      · exact preimage_one (action_tree σ E a).symm (ih j)

/-- When the relevant suffix addresses agree, a full action in E can
equally be computed using D on the suffix after taking the E-section. -/
theorem action_join_mixed (σ : ℕ → Bool) (D E : Forest n R)
    (a : Letter n (σ 0)) (x : Ray (width n σ) t)
    (y : Ray (fun i => width n σ (t+i)) k)
    (h : ∀ i : Fin (t+k), t ≤ i.val → ¬ changed σ D E i a (join x y)) :
    action σ E (t+k) a (join x y) = join (action σ E t a x)
      (action (shift σ t) D k (branch σ a t x) y) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [join_left]
    have hh := action_trunc σ E a (Nat.le_add_right t k) (join x y)
    rw [trunc_join_left] at hh
    exact congrFun hh i
  | right i =>
    have he := not_ne_iff.mp (h (Fin.natAdd t i) (Nat.le_add_right _ _))
    rw [join_right, action_digit, action_digit, join_right]
    unfold table
    rw [← he]
    have ht := trunc_join i.isLt.le x y
    change (coord n (σ (t+i.val)) (σ (t+i.val+1))
      (value D (σ (t+i.val+1)) (branch σ a (t+i.val)
        (trunc (Nat.add_le_add_left i.isLt.le t) (join x y))))).1 (y i) = _
    rw [ht, branch_join]
    rfl

theorem oracle_join_mixed (σ : ℕ → Bool) (D E : Forest n R)
    (a : Letter n (σ 0)) (b : Bool) (x : Ray (width n σ) t)
    (y : Ray (fun i => width n σ (t+i)) k)
    (h : ∀ i : Fin (t+k), t ≤ i.val →
      ¬ changed σ D E i a (source b (action σ E (t+k) a) (join x y))) :
    oracle b (action σ E (t+k) a) (join x y) =
      join (oracle b (action σ E t a) x)
        (oracle b (action (shift σ t) D k (branch σ a t (source b (action σ E t a) x))) y) := by
  cases b with
  | false => exact action_join_mixed σ D E a x y h
  | true =>
    let v := (action σ E (t+k) a).symm (join x y)
    let u := Ray.split (width n σ) t k v
    have hv : join u.1 u.2 = v := (Ray.split (width n σ) t k).symm_apply_apply v
    have ha := action_join_mixed σ D E a u.1 u.2 (by rw [hv]; exact h)
    have he : action σ E (t+k) a (join u.1 u.2) = join x y := by
      rw [hv]
      exact Equiv.apply_symm_apply _ _
    have hh := join_eq_iff.mp (ha.symm.trans he)
    have h₁ := (action σ E t a).eq_symm_apply.mpr hh.1
    have h₂ := (action (shift σ t) D k (branch σ a t u.1)).eq_symm_apply.mpr hh.2
    change v = join ((action σ E t a).symm x)
      ((action (shift σ t) D k (branch σ a t ((action σ E t a).symm x))).symm y)
    rw [← h₁, ← h₂]
    exact hv.symm

theorem read_join_mixed (σ : ℕ → Bool) (D E : Forest n R)
    (u : List (Signed (Letter n (σ 0)))) (x : Ray (width n σ) t)
    (y : Ray (fun i => width n σ (t+i)) k)
    (h : ∀ i : Fin (t+k), t ≤ i.val → ∀ j < u.length, ¬ touch σ D E i (join x y) u j) :
    readPerm (action σ E (t+k)) u (join x y) =
      join (readPerm (action σ E t) u x)
        (readPerm (action (shift σ t) D k) (residual σ E t x u) y) := by
  induction u generalizing x y with
  | nil => rfl
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    have he := oracle_join_mixed σ D E a b x y
      (fun i hi => h i hi 0 (by simp))
    simp only [readPerm, Equiv.trans_apply, he, residual]
    apply ih
    intro i hi j hj
    rw [← he]
    exact h i hi (j+1) (by simpa using hj)

theorem read_join (σ : ℕ → Bool) (E : Forest n R)
    (u : List (Signed (Letter n (σ 0)))) (x : Ray (width n σ) t)
    (y : Ray (fun i => width n σ (t+i)) k) :
    readPerm (action σ E (t+k)) u (join x y) =
      join (readPerm (action σ E t) u x)
        (readPerm (action (shift σ t) E k) (residual σ E t x u) y) := by
  apply read_join_mixed
  intro i hi j hj
  clear hj
  generalize join x y = z
  induction u generalizing j z with
  | nil => simp [touch]
  | cons a u ih =>
    obtain ⟨a,b⟩ := a
    cases j
    · simp [touch, changed]
    · exact ih _ _

/-- Compare an edited return with a return after switching to D at a
specified cut. The equality argument retains the given presentation of
the full ray length, including a cut at k/2. -/
private theorem hybrid_return (σ : ℕ → Bool) (D E : Forest n R)
    (u : List (Signed (Letter n (σ 0)))) (l r : ℕ) (hr : l+r=k)
    (y : Ray (width n σ) k) (he : readPerm (action σ E k) u y = y)
    (ha : ∀ i : Fin k, l ≤ i.val → ∀ j < u.length, ¬ touch σ D E i y u j) :
    let z := Ray.split (width n σ) l r ((Equiv.cast (congrArg (Ray (width n σ)) hr.symm)) y)
    readPerm (action (shift σ l) D r) (residual σ E l z.1 u) z.2 = z.2 := by
  subst k
  let z := Ray.split (width n σ) l r y
  have hej : join z.1 z.2 = y := (Ray.split (width n σ) l r).symm_apply_apply y
  have hread := read_join_mixed σ D E u z.1 z.2 (by rw [hej]; exact ha)
  have hb : readPerm (action σ E (l+r)) u (join z.1 z.2) = join z.1 z.2 := by
    rw [hej]; exact he
  exact (join_eq_iff.mp (hread.symm.trans hb)).2

theorem q_le_width (n : ℕ) (σ : ℕ → Bool) (i : ℕ) :
    Rates.q (n+1) ≤ (width n σ i : ℝ) := by
  unfold Rates.q width size
  split <;> push_cast <;> linarith

/-- For an arbitrary residual word, regularity of D controls full returns
in E provided E differs at most once at each absolute depth. -/
theorem sparse_full (hd : 401 ≤ n+1) (hreg : Regular D L) (hsp : Forest.Sparse D E)
    (hn : 1 ≤ N) (hL : N ≤ L) (hk : k ≤ N) (σ : ℕ → Bool)
    (u : List (Signed (Letter n (σ 0)))) (hr : Red u) (hne : u ≠ []) (hlen : u.length ≤ N)
    (hN : ∀ z ∈ u, z.1.height + k ≤ N+1) (hR : ∀ z ∈ u, z.1.height + k ≤ R+1) :
    uProb (fun y => readPerm (action σ E k) u y = y) ≤
      Rates.F (n+1) N * (Rates.ρ (n+1))^k := by
  let l := k/2
  have hl : l ≤ k := Nat.div_le_self _ _
  let hybrid : Ray (width n σ) k → Prop := fun y =>
    let z := Ray.splitAt (width n σ) hl y
    readPerm (action (shift σ l) D (k-l)) (residual σ E l z.1 u) z.2 = z.2
  let hit : ℕ → Fin N → Ray (width n σ) k → Prop := fun a j y =>
    ∃ ha : a < k, touch σ D E ⟨a,ha⟩ y u j.val
  refine Ray.sparse_change (Rates.q_ge hd) (fun i _ => q_le_width n σ i)
    (Rates.inv_lt_β hd).le (Rates.β_le_one hd) (Rates.R_nonneg hd N)
    (fun y => readPerm (action σ E k) u y = y) hybrid hit ?_ ?_ ?_
  · intro p
    change uProb (fun y => hybrid ((Ray.splitAt (width n σ) hl).symm (p,y))) ≤ _
    simp only [hybrid, Equiv.apply_symm_apply]
    exact hreg N hn hL (shift σ l) (k-l) (by omega) (residual σ E l p u)
      (residual_red σ E p hr) (residual_ne_nil σ E p hne)
      (by simpa using hlen)
      (residual_depth σ E p (by rw [Nat.add_sub_of_le hl]; exact hN))
      (residual_depth σ E p (by rw [Nat.add_sub_of_le hl]; exact hR))
  · intro y hy hnret
    by_contra hc
    apply hnret
    apply hybrid_return σ D E u l (k-l) (Nat.add_sub_of_le hl) y hy
    intro i hi j hj he
    exact hc ⟨i.val, mem_Ico.mpr ⟨hi,i.isLt⟩, ⟨j,hj.trans_le hlen⟩, i.isLt, he⟩
  · intro a _ j x y hx hy i hi
    obtain ⟨ha, hax⟩ := hx
    obtain ⟨_, hay⟩ := hy
    exact touch_one σ hsp ⟨a,ha⟩ u j.val x y hax hay i hi

/-- Sparse-change bound after any fixed input prefix, including prefixes
already determined by a previous segment of a marked trajectory. -/
theorem sparse_return (hd : 401 ≤ n+1) (hreg : Regular D L) (hsp : Forest.Sparse D E)
    (hn : 1 ≤ N) (hL : N ≤ L) (hk : t+k ≤ N) (σ : ℕ → Bool)
    (u : List (Signed (Letter n (σ 0)))) (hr : Red u) (hne : u ≠ []) (hlen : u.length ≤ N)
    (hN : ∀ z ∈ u, z.1.height + (t+k) ≤ N+1)
    (hR : ∀ z ∈ u, z.1.height + (t+k) ≤ R+1) (x : Ray (width n σ) t) :
    uProb (fun y : Ray (fun i => width n σ (t+i)) k =>
      let z := (Ray.split (width n σ) t k).symm (x,y)
      readPerm (action σ E (t+k)) u z = z) ≤
        Rates.F (n+1) N * (Rates.ρ (n+1))^k := by
  refine le_trans ?_ (sparse_full (k := k) hd hreg hsp hn hL (by omega)
    (shift σ t) (residual σ E t x u) (residual_red σ E x hr)
    (residual_ne_nil σ E x hne) (by simpa using hlen)
    (residual_depth σ E x hN) (residual_depth σ E x hR))
  apply uProb_mono
  intro y hy
  change readPerm (action σ E (t+k)) u (join x y) = join x y at hy
  rw [read_join] at hy
  exact (join_eq_iff.mp hy).2

end Caprace.Probe


import K345.Defs

namespace K345.Squares
open Matrix
open scoped commutatorElement

variable {n : ℕ} {S V : Subgroup (MU n)}
variable {i j t : Fin n} {a b : ℤ} {k l : ℕ} {x y : MU n}

/-- A path of k+1 edges. We use the same indexing as lowerCentralSeries. -/
inductive Trail (S : Subgroup (MU n)) : ℕ → Fin n → Fin n → ℤ → Prop
  | edge {i j : Fin n} {x : MU n} (hx : x ∈ S) (hij : i < j) :
      Trail S 0 i j (x.val i j)
  | cons {k : ℕ} {i t j : Fin n} {x : MU n} {a : ℤ}
      (hx : x ∈ S) (hit : i < t) (h : Trail S k t j a) :
      Trail S (k+1) i j (x.val i t * a)

theorem Trail.lt (h : Trail S k i j a) : i < j := by
  induction h with
  | edge _ hij => exact hij
  | cons _ hit _ ih => exact hit.trans ih

theorem Trail.mono (h : Trail S k i j a) (hSV : S ≤ V) : Trail V k i j a := by
  induction h with
  | edge hx hij => exact .edge (hSV hx) hij
  | cons hx hit _ ih => exact .cons (hSV hx) hit ih

theorem Trail.append (h : Trail S k i j a) (hx : x ∈ S) (hjt : j < t) :
    Trail S (k+1) i t (a * x.val j t) := by
  induction h with
  | edge hy hij => exact .cons hy hij (.edge hx hjt)
  | cons hy hir _ ih =>
      rw [mul_assoc]
      exact .cons hy hir (ih hjt)

theorem Trail.split {p q : ℕ} (h : Trail S k i j a) (hk : k = p+q+1) :
    ∃ (t : Fin n) (u v : ℤ), Trail S p i t u ∧ Trail S q t j v ∧ a = u*v := by
  induction p generalizing k i a with
  | zero =>
      rw [Nat.zero_add] at hk
      subst k
      cases h with
      | cons hx hit rest => exact ⟨_, _, _, .edge hx hit, rest, rfl⟩
  | succ p ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases h with
          | cons hx hit rest =>
              obtain ⟨t, u, v, hl, hr, he⟩ := ih rest (by omega)
              refine ⟨t, _, v, .cons hx hit hl, hr, ?_⟩
              rw [he, mul_assoc]

/-- Integer sums of signed path products, with a lower bound on length. -/
inductive Coeff (S : Subgroup (MU n)) (k : ℕ) (i j : Fin n) : ℤ → Prop
  | zero : Coeff S k i j 0
  | word {l : ℕ} {a : ℤ} (hk : k ≤ l) (h : Trail S l i j a) : Coeff S k i j a
  | add {a b : ℤ} (ha : Coeff S k i j a) (hb : Coeff S k i j b) : Coeff S k i j (a+b)
  | neg {a : ℤ} (ha : Coeff S k i j a) : Coeff S k i j (-a)

theorem Coeff.weaken (h : Coeff S (k+1) i j a) : Coeff S k i j a := by
  induction h with
  | zero => exact .zero
  | word hk ht => exact .word (by omega) ht
  | add _ _ ha hb => exact .add ha hb
  | neg _ ha => exact .neg ha

theorem Coeff.post (h : Coeff S k i j a) (hx : x ∈ S) (hjt : j < t) :
    Coeff S (k+1) i t (a * x.val j t) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | word hk ht => exact .word (Nat.succ_le_succ hk) (ht.append hx hjt)
  | add _ _ ha hb => rw [add_mul]; exact .add ha hb
  | neg _ ha => rw [neg_mul]; exact .neg ha

theorem Coeff.pre (h : Coeff S k i j a) (hx : x ∈ S) (hti : t < i) :
    Coeff S (k+1) t j (x.val t i * a) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | word hk ht => exact .word (Nat.succ_le_succ hk) (.cons hx hti ht)
  | add _ _ ha hb => rw [mul_add]; exact .add ha hb
  | neg _ ha => rw [mul_neg]; exact .neg ha

theorem Coeff.sum {α : Type*} (s : Finset α) (f : α → ℤ)
    (h : ∀ t, Coeff S k i j (f t)) : Coeff S k i j (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert t s ht ih => rw [Finset.sum_insert ht]; exact .add (h t) ih

def Bound (S : Subgroup (MU n)) (k : ℕ) (X : Mat n) : Prop :=
  ∀ i j, Coeff S k i j (X i j)

variable {X Y : Mat n}

theorem Bound.add (h : Bound S k X) (h' : Bound S k Y) : Bound S k (X+Y) :=
  fun i j => .add (h i j) (h' i j)

theorem Bound.neg (h : Bound S k X) : Bound S k (-X) := fun i j => .neg (h i j)

theorem Bound.sub (h : Bound S k X) (h' : Bound S k Y) : Bound S k (X-Y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem Bound.post (h : Bound S k X) (hx : x ∈ S) (hu : Upper x) :
    Bound S (k+1) (X * (x.val-1)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Coeff.sum
  intro t
  by_cases ht : t < j
  · rw [Matrix.sub_apply, Matrix.one_apply_ne ht.ne, sub_zero]
    exact (h i t).post hx ht
  · rw [hu t j (le_of_not_gt ht), mul_zero]
    exact .zero

theorem Bound.pre (h : Bound S k X) (hx : x ∈ S) (hu : Upper x) :
    Bound S (k+1) ((x.val-1) * X) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Coeff.sum
  intro t
  by_cases ht : i < t
  · rw [Matrix.sub_apply, Matrix.one_apply_ne ht.ne, sub_zero]
    exact (h t j).pre hx ht
  · rw [hu i t (le_of_not_gt ht), zero_mul]
    exact .zero

theorem Bound.right (h : Bound S k X) (hx : x ∈ S) (hu : Upper x) :
    Bound S k (X * x.val) := by
  have h' : Bound S k (X * (x.val - 1)) := fun i j => (h.post hx hu i j).weaken
  rw [mul_sub, mul_one] at h'
  simpa only [sub_add_cancel] using h'.add h

def controlled (S : Subgroup (MU n)) (hu : ∀ x ∈ S, Upper x) (k : ℕ) :
    Subgroup (MU n) where
  carrier := {x | x ∈ S ∧ Bound S k (x.val - 1)}
  one_mem' := by
    refine ⟨S.one_mem, ?_⟩
    rw [Units.val_one, sub_self]
    exact fun _ _ => .zero
  mul_mem' := by
    intro x y hx hy
    refine ⟨S.mul_mem hx.1 hy.1, ?_⟩
    rw [Units.val_mul, show x.val * y.val - 1 =
      (x.val-1) * y.val + (y.val-1) by rw [sub_mul, one_mul, sub_add_sub_cancel]]
    exact (hx.2.right hy.1 (hu _ hy.1)).add hy.2
  inv_mem' := by
    intro x hx
    have hi := S.inv_mem hx.1
    refine ⟨hi, ?_⟩
    have hm := (hx.2.right hi (hu _ hi)).neg
    rw [sub_mul, Units.mul_inv, one_mul, neg_sub] at hm
    exact hm

theorem controlled_lcs (hu : ∀ x ∈ S, Upper x) (k : ℕ) :
    S.lowerCentralSeries k ≤ controlled S hu k := by
  induction k with
  | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      intro x hx
      refine ⟨hx, ?_⟩
      intro i j
      by_cases h : i < j
      · rw [Matrix.sub_apply, Matrix.one_apply_ne h.ne, sub_zero]
        exact .word le_rfl (.edge hx h)
      · rw [hu x hx i j (le_of_not_gt h)]
        exact .zero
  | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      apply Subgroup.commutator_le.mpr
      intro x hx y hy
      have h : x ∈ S ∧ Bound S k (x.val-1) := ih hx
      refine ⟨S.commutator_le_self (Subgroup.commutator_mem_commutator h.1 hy), ?_⟩
      have hxy := (h.2.post hy (hu y hy)).sub (h.2.pre hy (hu y hy))
      have hxi := S.inv_mem h.1
      have hyi := S.inv_mem hy
      have hfinal := (hxy.right hxi (hu _ hxi)).right hyi (hu _ hyi)
      have he : (x.val-1)*(y.val-1) - (y.val-1)*(x.val-1) =
          x.val*y.val - y.val*x.val := by noncomm_ring
      rw [he, sub_mul, mul_assoc y.val, Units.mul_inv, mul_one, sub_mul,
        Units.mul_inv] at hfinal
      rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul]
      exact hfinal

end K345.Squares

import Mathlib

/-!
A capped count of all orders of a finite set yielding a prescribed product.
A nonzero cell has a witness, and a cell equal to one has a unique witness.
-/

set_option autoImplicit false
namespace K1223

variable {G : Type} [Group G] [DecidableEq G]

/-- The natural-number argument is the number of deletions remaining. -/
noncomputable def row : ℕ → Finset G → G → ℕ :=
  Nat.rec (motive := fun _ => Finset G → G → ℕ)
    (fun _ g => if g = 1 then 1 else 0)
    (fun _ prev S g => min 2 (∑ a ∈ S, prev (S.erase a) (a⁻¹ * g)))

private def orders (S : Finset G) (g : G) (l : List G) : Prop :=
  l.Nodup ∧ l.toFinset = S ∧ l.prod = g

private theorem orders_cons {S : Finset G} {g a : G} {l : List G} :
    orders S g (a :: l) ↔ a ∈ S ∧ orders (S.erase a) (a⁻¹ * g) l := by
  unfold orders
  rw [List.nodup_cons, List.toFinset_cons, List.prod_cons]
  constructor
  · rintro ⟨⟨h, hn⟩, rfl, rfl⟩
    have ht : a ∉ l.toFinset := by simpa using h
    exact ⟨Finset.mem_insert_self _ _, hn, (Finset.erase_insert ht).symm,
      (inv_mul_cancel_left a l.prod).symm⟩
  · rintro ⟨ha, hn, ht, hp⟩
    have h : a ∉ l := by rw [← List.mem_toFinset, ht]; exact Finset.notMem_erase _ _
    exact ⟨⟨h, hn⟩, by rw [ht, Finset.insert_erase ha], by rw [hp, mul_inv_cancel_left]⟩

private theorem orders_nil {S : Finset G} {g : G} (h : orders S g []) : S = ∅ :=
  h.2.1.symm

omit [Group G] in
private theorem capped_one (S : Finset G) (f : G → ℕ) :
    min 2 (∑ a ∈ S, f a) = 1 ↔
      ∃ a ∈ S, f a = 1 ∧ ∀ b ∈ S, b ≠ a → f b = 0 := by
  constructor
  · intro h
    have hp : 0 < ∑ a ∈ S, f a := by omega
    obtain ⟨a, ha, hfa⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le (f i))).mp hp
    have hsplit := S.sum_erase_add f ha
    have hz : ∑ b ∈ S.erase a, f b = 0 := by omega
    exact ⟨a, ha, by omega, fun b hb hba =>
      Finset.sum_eq_zero_iff.mp hz b (Finset.mem_erase.mpr ⟨hba, hb⟩)⟩
  · rintro ⟨a, ha, ho, hz⟩
    rw [Finset.sum_eq_single a hz (fun h => (h ha).elim), ho]
    decide

private theorem row_fibres (k : ℕ) (S : Finset G) (g : G) (hk : S.card = k) :
    (0 < row k S g ↔ ∃ l, orders S g l) ∧
    (row k S g = 1 ↔ ∃! l, orders S g l) := by
  induction k generalizing S g with
  | zero =>
    have he := Finset.card_eq_zero.mp hk
    subst S
    have ho (l : List G) : orders ∅ g l ↔ l = [] ∧ g = 1 := by
      cases l with
      | nil => simp [orders, eq_comm]
      | cons => simp [orders_cons]
    change (0 < (if g = 1 then 1 else 0 : ℕ) ↔ _) ∧
      ((if g = 1 then 1 else 0 : ℕ) = 1 ↔ _)
    simp only [ho]
    by_cases h : g = 1 <;> simp [h, ExistsUnique]
  | succ k ih =>
    have ne : S ≠ ∅ := by intro h; simp [h] at hk
    let f (a : G) := row k (S.erase a) (a⁻¹ * g)
    have hi (a : G) (ha : a ∈ S) :=
      ih (S.erase a) (a⁻¹ * g) (by rw [Finset.card_erase_of_mem ha, hk]; rfl)
    change (0 < min 2 (∑ a ∈ S, f a) ↔ _) ∧
      (min 2 (∑ a ∈ S, f a) = 1 ↔ _)
    constructor
    · rw [lt_min_iff, Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le (f i))]
      constructor
      · rintro ⟨_, a, ha, hp⟩
        obtain ⟨l, hl⟩ := (hi a ha).1.mp hp
        exact ⟨a :: l, orders_cons.mpr ⟨ha, hl⟩⟩
      · rintro ⟨_ | ⟨a, l⟩, hl⟩
        · exact (ne (orders_nil hl)).elim
        obtain ⟨ha, h⟩ := orders_cons.mp hl
        exact ⟨by decide, a, ha, (hi a ha).1.mpr ⟨l, h⟩⟩
    · rw [capped_one]
      constructor
      · rintro ⟨a, ha, ho, hz⟩
        obtain ⟨l, hl, hu⟩ := (hi a ha).2.mp ho
        refine ⟨a :: l, orders_cons.mpr ⟨ha, hl⟩, ?_⟩
        intro w hw
        cases w with
        | nil => exact (ne (orders_nil hw)).elim
        | cons b m =>
          obtain ⟨hb, hm⟩ := orders_cons.mp hw
          have he : b = a := by
            by_contra h
            have hp : 0 < f b := (hi b hb).1.mpr ⟨m, hm⟩
            exact (Nat.ne_of_gt hp) (hz b hb h)
          subst b
          exact congrArg (List.cons a) (hu _ hm)
      · rintro ⟨l, hl, hu⟩
        cases l with
        | nil => exact (ne (orders_nil hl)).elim
        | cons a w =>
          obtain ⟨ha, hw⟩ := orders_cons.mp hl
          refine ⟨a, ha, (hi a ha).2.mpr ⟨w, hw, ?_⟩, ?_⟩
          · intro m hm
            exact (List.cons.inj (hu (a :: m) (orders_cons.mpr ⟨ha, hm⟩))).2
          · intro b hb hba
            by_contra h
            obtain ⟨m, hm⟩ := (hi b hb).1.mp (Nat.pos_of_ne_zero h)
            exact hba (List.cons.inj (hu (b :: m) (orders_cons.mpr ⟨hb, hm⟩))).1

theorem row_one (S : Finset G) (g : G) :
    row S.card S g = 1 ↔ ∃! l : List G, l.Nodup ∧ l.toFinset = S ∧ l.prod = g :=
  (row_fibres S.card S g rfl).2

variable (G) [Fintype G]

/-- Largest support size at which a cell is a singleton. -/
noncomputable def degree : ℕ :=
  (Finset.univ : Finset G).powerset.sup fun S =>
    (Finset.univ : Finset G).sup fun g => if row S.card S g = 1 then S.card else 0

theorem le_degree {k : ℕ} (hk : 0 < k) :
    k ≤ degree G ↔ ∃ (S : Finset G) (g : G), k ≤ S.card ∧ row S.card S g = 1 := by
  let score (S : Finset G) (g : G) := if row S.card S g = 1 then S.card else 0
  let best (S : Finset G) := (Finset.univ : Finset G).sup (score S)
  change k ≤ (Finset.univ : Finset G).powerset.sup best ↔ _
  constructor
  · intro h
    obtain ⟨S, _, hS⟩ := (Finset.univ : Finset G).powerset.exists_mem_eq_sup
      ⟨∅, by simp⟩ best
    obtain ⟨g, _, hg⟩ := (Finset.univ : Finset G).exists_mem_eq_sup
      Finset.univ_nonempty (score S)
    have eq : best S = score S g := hg
    rw [hS, eq] at h
    unfold score at h
    split at h
    · exact ⟨S, g, h, by assumption⟩
    · omega
  · rintro ⟨S, g, hs, hg⟩
    refine le_trans (b := best S) ?_ (Finset.le_sup (f := best) (b := S) (by simp))
    refine le_trans (b := score S g) ?_ (Finset.le_sup (f := score S) (Finset.mem_univ g))
    simpa [score, hg] using hs

end K1223


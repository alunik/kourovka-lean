import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group

/-!
# Integer corrections along noncrossing coset classes

The marks of a side are cosets with an integer correction.  Triangle
order is deduced from distance comparisons.  All identities take place
in the original extension group, before imposing a power relation.
-/

namespace K2148.Correction
open List

variable {C E G : Type*} [Group E]

/-- No two different classes have alternating representatives. -/
def Noncrossing (l : List C) : Prop :=
  ∀ x y : C, [x, y, x, y] <+ l → x = y

theorem Noncrossing.sublist {l r : List C} (h : Noncrossing l) (hs : r <+ l) :
    Noncrossing r :=
  fun x y hxy => h x y (hxy.trans hs)

/-- Product of the prescribed powers in the given order. -/
def word (f : C → E) (l : List (C × ℤ)) : E :=
  (l.map fun p => f p.1 ^ p.2).prod

@[simp] theorem word_nil (f : C → E) : word f [] = 1 := by simp [word]

@[simp] theorem word_cons (f : C → E) (x : C) (i : ℤ) (l : List (C × ℤ)) :
    word f ((x, i) :: l) = f x ^ i * word f l := by simp [word]

theorem word_append (f : C → E) (l r : List (C × ℤ)) :
    word f (l ++ r) = word f l * word f r := by simp [word]

section Balance

variable [DecidableEq C]

/-- Total correction assigned to one coset. -/
def total (l : List (C × ℤ)) (x : C) : ℤ :=
  (l.map fun p => if p.1 = x then p.2 else 0).sum

@[simp] theorem total_cons (x : C) (i : ℤ) (l : List (C × ℤ)) (y : C) :
    total ((x, i) :: l) y = (if x = y then i else 0) + total l y := by simp [total]

theorem total_append (l r : List (C × ℤ)) (x : C) :
    total (l ++ r) x = total l x + total r x := by simp [total]

theorem total_zero_of_absent {l : List (C × ℤ)} {x : C} (h : x ∉ l.map Prod.fst) :
    total l x = 0 := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨y, j⟩ := p
    simp only [map_cons, mem_cons, not_or] at h
    rw [total_cons, ite_eq_right (Ne.symm h.1), ih h.2, zero_add]

private theorem first_occurrence {l : List (C × ℤ)} {x : C} (h : x ∈ l.map Prod.fst) :
    ∃ (a : List (C × ℤ)) (j : ℤ) (b : List (C × ℤ)),
      l = a ++ (x, j) :: b ∧ x ∉ a.map Prod.fst := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨y, j⟩ := p
    by_cases he : x = y
    · subst y
      exact ⟨[], j, l, rfl, by simp⟩
    · simp only [map_cons, mem_cons, he, false_or] at h
      obtain ⟨a, k, b, ha, hb⟩ := ih h
      exact ⟨(y, j) :: a, k, b, by rw [ha, cons_append], by simp [he, hb]⟩

omit [DecidableEq C] in
/-- The interval before the next occurrence of a class cannot share
a different class with the rest of the word. -/
theorem Noncrossing.gap {x : C} {a b : List C}
    (hn : Noncrossing (x :: (a ++ x :: b))) (hx : x ∉ a)
    {y : C} (ha : y ∈ a) : y ∉ b := by
  intro hb
  have he := hn x y (((singleton_sublist.mpr ha).append
    ((singleton_sublist.mpr hb).cons_cons x)).cons_cons x)
  exact hx (he.symm ▸ ha)

/-- A balanced word over nested classes evaluates to one, without any
commutation assumption on the images of different classes. -/
theorem word_one (f : C → E) (l : List (C × ℤ))
    (hn : Noncrossing (l.map Prod.fst)) (hb : ∀ x, total l x = 0) :
    word f l = 1 := by
  suffices ∀ n : ℕ, ∀ r : List (C × ℤ), r.length ≤ n →
      Noncrossing (r.map Prod.fst) → (∀ x, total r x = 0) → word f r = 1 from
    this l.length l le_rfl hn hb
  intro n
  induction n with
  | zero =>
    intro r hr _ _
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | succ n ih =>
    intro r hr hnc hbal
    cases r with
    | nil => simp
    | cons p t =>
      obtain ⟨x, i⟩ := p
      simp only [length_cons, Nat.succ_le_succ_iff] at hr
      by_cases hx : x ∈ t.map Prod.fst
      · obtain ⟨a, j, b, rfl, ha⟩ := first_occurrence hx
        simp only [map_cons, map_append] at hnc
        simp only [length_append, length_cons] at hr
        have za : ∀ y, total a y = 0 := by
          intro y
          by_cases hy : y ∈ a.map Prod.fst
          · have he : x ≠ y := fun he => ha (he.symm ▸ hy)
            have hz := total_zero_of_absent (hnc.gap ha hy)
            simpa [total_append, he, hz] using hbal y
          · exact total_zero_of_absent hy
        have zb : ∀ y, total ((x,i+j) :: b) y = 0 := by
          intro y
          by_cases h : x = y <;> simpa [total_append, za, h, add_assoc] using hbal y
        have wa := ih a (by omega) (hnc.sublist
          ((sublist_append_left _ _).trans (sublist_cons_self _ _))) za
        have wb := ih ((x,i+j) :: b) (by simp only [length_cons]; omega)
          (hnc.sublist ((sublist_append_right _ _).trans (sublist_cons_self _ _))) zb
        rw [word_cons, word_append, wa, one_mul, word_cons, ← mul_assoc, ← zpow_add]
        rw [word_cons] at wb
        exact wb
      · have hi : i = 0 := by simpa [total_zero_of_absent hx] using hbal x
        have ht : ∀ y, total t y = 0 := by intro y; simpa [hi] using hbal y
        have wt := ih t hr (hnc.sublist (sublist_cons_self _ _)) ht
        simp [hi, wt]

end Balance

section Order
variable {V : Type*} {d : V → V → ℕ} {δ : V → C → ℕ}
  {a b c : V} {l m r : List C}

/-- The distance comparisons needed on one side. -/
structure OrderedSide (d : V → V → ℕ) (δ : V → C → ℕ)
    (a b : V) (l : List C) : Prop where
  increasing : l.Pairwise fun x y => δ a x < δ a y
  through : ∀ x ∈ l, d a b = δ a x + 1 + δ b x
  diameter : ∀ x, d a b ≤ δ a x + 1 + δ b x

theorem OrderedSide.sublist (ho : OrderedSide d δ a b l) (hs : r <+ l) :
    OrderedSide d δ a b r where
  increasing := ho.increasing.sublist hs
  through x hx := ho.through x (hs.subset hx)
  diameter := ho.diameter

/-- Two different cosets cannot alternate in triangle boundary order.
Splitting a putative alternation between the three sides leaves only
distance equalities and inequalities. -/
theorem triangle_noncrossing (hab : OrderedSide d δ a b l)
    (hbc : OrderedSide d δ b c m) (hca : OrderedSide d δ c a r) :
    Noncrossing (l ++ m ++ r) := by
  intro x y h
  rw [append_assoc] at h
  obtain ⟨p, qr, he, hp, hqr⟩ := sublist_append_iff.mp h
  obtain ⟨q, s, rfl, hq, hs⟩ := sublist_append_iff.mp hqr
  obtain ⟨op, tp, bp⟩ := hab.sublist hp
  obtain ⟨oq, tq, bq⟩ := hbc.sublist hq
  obtain ⟨os, ts, bs⟩ := hca.sublist hs
  have bp' := And.intro (bp x) (bp y)
  have bq' := And.intro (bq x) (bq y)
  have bs' := And.intro (bs x) (bs y)
  clear hab hbc hca hp hq hs bp bq bs
  simp only [cons_eq_append_iff, nil_eq_append_iff] at he
  rcases he with ⟨rfl, he⟩ | ⟨p, rfl, ⟨rfl, he⟩ | ⟨p, rfl, ⟨rfl, he⟩ |
    ⟨p, rfl, ⟨rfl, he⟩ | ⟨p, rfl, rfl, he⟩⟩⟩⟩
  all_goals
    simp only [pairwise_cons, mem_cons, not_mem_nil, or_false, forall_eq,
      forall_eq_or_imp, Pairwise.nil, and_true] at op tp
  all_goals try omega
  all_goals
    symm at he
    simp only [cons_eq_append_iff, nil_eq_append_iff] at he
  · rcases he with ⟨rfl, rfl⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ |
      ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨q, rfl, rfl, rfl⟩⟩⟩⟩
    all_goals simp at oq tq os ts
    all_goals omega
  · rcases he with ⟨rfl, rfl⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ |
      ⟨q, rfl, rfl, rfl⟩⟩⟩
    all_goals simp at oq tq os ts
    all_goals omega
  · rcases he with ⟨rfl, rfl⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨q, rfl, rfl, rfl⟩⟩
    all_goals simp at oq tq os ts
    all_goals omega
end Order

section Steps

/-- Reversing an edge reverses the order and negates all corrections. -/
def backwards (l : List (C × ℤ)) : List (C × ℤ) :=
  l.reverse.map fun p => (p.1, -p.2)

theorem word_backwards (f : C → E) (l : List (C × ℤ)) :
    word f (backwards l) = (word f l)⁻¹ := by
  induction l with
  | nil => simp [backwards]
  | cons p l ih =>
    obtain ⟨x,i⟩ := p
    have h : backwards ((x,i) :: l) = backwards l ++ [(x,-i)] := by simp [backwards]
    rw [h, word_append, ih]
    simp [mul_inv_rev]

variable [Group G] [MulAction G C]

/-- Left translation of all cosets on an edge. -/
def translate (t : G) (l : List (C × ℤ)) : List (C × ℤ) :=
  l.map fun p => (t • p.1, p.2)

/-- A family of conjugates indexed by cosets. -/
def Equivariant (p : E →* G) (f : C → E) : Prop :=
  ∀ e x, f (p e • x) = e * f x * e⁻¹

/-- The updated step, using the original starting vertex throughout. -/
def step (f : C → E) (a : G) (l : List (C × ℤ)) (e : E) : E :=
  word (fun x => f (a⁻¹ • x)) l * e

theorem step_translate (f : C → E) (a t : G) (l : List (C × ℤ)) (e : E) :
    step f (t * a) (translate t l) e = step f a l e := by
  simp [step, word, translate, Function.comp_def, mul_smul]

theorem step_power (f : C → E) (a : G) (x : C) (i k : ℤ) :
    step f a [(a • x,i)] (f x ^ k) = f x ^ (k+i) := by
  simp [step, add_comm k i, zpow_add]

variable {p : E →* G} {f : C → E} {a b c : G} {e g : E}

theorem word_shifted (hf : Equivariant p f) (he : a * p e = b) (l : List (C × ℤ)) :
    word (fun x => f (b⁻¹ • x)) l =
      e⁻¹ * word (fun x => f (a⁻¹ • x)) l * e := by
  subst b
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨x, i⟩ := q
    rw [word_cons, word_cons, ih, mul_inv_rev, mul_smul, ← map_inv, hf, conj_zpow, inv_inv]
    group

/-- The paired side may be translated by an arbitrary group element. -/
theorem step_reverse_translate (hf : Equivariant p f) (he : a * p e = b)
    (t : G) (l : List (C × ℤ)) :
    step f (t * b) (translate t (backwards l)) e⁻¹ = (step f a l e)⁻¹ := by
  rw [step_translate, step, step, word_backwards, word_shifted hf he]
  group

theorem step_reverse (hf : Equivariant p f) (he : a * p e = b)
    (l : List (C × ℤ)) :
    step f b (backwards l) e⁻¹ = (step f a l e)⁻¹ := by
  rw [step, step, word_backwards, word_shifted hf he]
  group

variable [DecidableEq C] {l m r : List (C × ℤ)}

/-- Moving all old steps to the right produces a single nested word. -/
theorem triangle_of_noncrossing (hf : Equivariant p f) (he : a * p e = b)
    (hg : b * p g = c) (k : E)
    (hn : Noncrossing ((l ++ m ++ r).map Prod.fst))
    (hb : ∀ x, total (l ++ m ++ r) x = 0) :
    step f a l e * step f b m g * step f c r k = e * g * k := by
  have he' : a * p (e * g) = c := by rw [map_mul, ← mul_assoc, he, hg]
  have h := word_one (fun x => f (a⁻¹ • x)) _ hn hb
  rw [word_append, word_append] at h
  unfold step
  rw [word_shifted hf he m, word_shifted hf he' r]
  calc
    _ = word (fun x => f (a⁻¹ • x)) l * word (fun x => f (a⁻¹ • x)) m *
        word (fun x => f (a⁻¹ • x)) r * (e * g * k) := by group
    _ = e * g * k := by rw [h, one_mul]

/-- Original distances and the zero sum at each marked coset suffice for
exact equality of the old and new triangle products in the extension. -/
theorem triangle_preserved {d : G → G → ℕ} {δ : G → C → ℕ}
    (hf : Equivariant p f) (he : a * p e = b) (hg : b * p g = c) (k : E)
    (hab : OrderedSide d δ a b (l.map Prod.fst))
    (hbc : OrderedSide d δ b c (m.map Prod.fst))
    (hca : OrderedSide d δ c a (r.map Prod.fst))
    (hb : ∀ x, total (l ++ m ++ r) x = 0) :
    step f a l e * step f b m g * step f c r k = e * g * k := by
  apply triangle_of_noncrossing hf he hg k _ hb
  rw [map_append, map_append]
  exact triangle_noncrossing hab hbc hca

end Steps

end K2148.Correction

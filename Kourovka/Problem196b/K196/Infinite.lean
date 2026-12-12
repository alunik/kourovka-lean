import K196.Basic
import Mathlib.Algebra.Group.Conj

/-!
# Infinite index after one leaf is omitted

Write B for the factor opposite A i. It suffices to keep track of the first
syllable of a reduced expression after left multiplication by r⁻¹. Multiplying
on the right by B never introduces a first syllable in A i. Each A i-step in
a retained generator occurs outside R, so it cannot introduce one either.
-/

namespace K196

namespace LeafIndex

variable {G : Type*} [Group G] {A : Bool → Subgroup G} {i j : Bool}

/-- Existence of a nonempty reduced expression with the given initial side. -/
private def Starts (A : Bool → Subgroup G) (i : Bool) (x : G) : Prop :=
  ∃ w : List G, w ≠ [] ∧ Reduced A i w ∧ w.prod = x

private lemma single {a : G} (ha : a ∈ A i) (hna : a ∉ A (!i)) : Starts A i a :=
  ⟨[a], List.cons_ne_nil _ _, ⟨ha, hna, trivial⟩, by simp⟩

private lemma cons {a x : G} (ha : a ∈ A i) (hna : a ∉ A (!i))
    (hx : Starts A (!i) x) : Starts A i (a * x) := by
  obtain ⟨w, _, hw, rfl⟩ := hx
  exact ⟨a :: w, List.cons_ne_nil _ _, ⟨ha, hna, hw⟩, by rw [List.prod_cons]⟩

private lemma absorb {a h : G} (ha : a ∈ A i) (hna : a ∉ A (!i))
    (hh : h ∈ A i) (hh' : h ∈ A (!i)) : Starts A i (a * h) :=
  single ((A i).mul_mem ha hh) (fun hmem => hna (((A (!i)).mul_mem_cancel_right hh').mp hmem))

/-- One extra syllable can erase the initial side only when the whole
expression collapses into the intersection, with the extra syllable on side i. -/
private lemma append_one {y : G} (hy : y ∈ A j) {w : List G}
    (hne : w ≠ []) (hw : Reduced A i w) :
    Starts A i (w.prod * y) ∨
      (j = i ∧ w.prod * y ∈ A i ∧ w.prod * y ∈ A (!i)) := by
  induction w generalizing i with
  | nil => contradiction
  | cons a w ih =>
    obtain ⟨ha, hna, htail⟩ := hw
    rw [List.prod_cons]
    by_cases hempty : w = []
    · subst w
      rw [List.prod_nil, mul_one]
      by_cases hj : j = i
      · subst j
        have hay := (A i).mul_mem ha hy
        by_cases h : a * y ∈ A (!i)
        · exact Or.inr ⟨rfl, hay, h⟩
        · exact Or.inl (single hay h)
      · have hj' : j = !i := by
          cases j <;> cases i <;> first | rfl | exact (hj rfl).elim
        subst j
        left
        by_cases h : y ∈ A i
        · exact absorb ha hna h hy
        · exact cons ha hna (single hy (by simpa only [Bool.not_not] using h))
    · left
      rw [mul_assoc]
      rcases ih hempty htail with h | ⟨_, hh, hh'⟩
      · exact cons ha hna h
      · rw [Bool.not_not] at hh'
        exact absorb ha hna hh' hh

/-- Apply the previous lemma to the inverse step. -/
private lemma avoid_mul {x y : G} (hx : ¬ Starts A i x) (hy : y ∈ A j)
    (h : j = i → x ∉ A i) : ¬ Starts A i (x * y) := by
  rintro ⟨w, hne, hw, he⟩
  have hstep := append_one ((A j).inv_mem hy) hne hw
  rw [he, mul_inv_cancel_right] at hstep
  rcases hstep with h' | ⟨hj, hx', _⟩
  · exact hx h'
  · exact h hj hx'

private lemma avoid_other {x y : G} (hx : ¬ Starts A i x) (hy : y ∈ A (!i)) :
    ¬ Starts A i (x * y) :=
  avoid_mul hx hy (fun h => (Bool.not_ne_self i h).elim)

variable {K R : Subgroup G} {r : G}

private lemma retained [hn : K.Normal] (hK : K ≤ R) (hi : A i ≤ R)
    {x t a : G} (hx : x ∈ K ∧ ¬ Starts A i (r⁻¹ * x))
    (ht : t ∈ A (!i)) (hrt : r⁻¹ * t ∉ R) (ha : a ∈ A i) (hak : a ∈ K) :
    x * (t * a * t⁻¹) ∈ K ∧ ¬ Starts A i (r⁻¹ * (x * (t * a * t⁻¹))) := by
  refine ⟨K.mul_mem hx.1 (hn.conj_mem a hak t), ?_⟩
  have hout : r⁻¹ * x * t ∉ A i := by
    intro hm
    have hk := hK (hn.conj_mem x hx.1 r⁻¹)
    rw [inv_inv] at hk
    apply hrt
    apply (R.mul_mem_cancel_left hk).mp
    simpa only [mul_assoc, mul_inv_cancel_left] using hi hm
  have step := avoid_mul (avoid_other hx.2 ht) ha (fun _ => hout)
  simpa only [mul_assoc] using avoid_other step ((A (!i)).inv_mem ht)

/-- The initial side i is forbidden for every element of r⁻¹M. -/
private lemma avoid_leaf (hA : ProperAmalgam A) [K.Normal] (hK : K ≤ R)
    (hi : A i ≤ R) (hr : r ∈ A (!i)) {x : G} (hx : x ∈ leafGroup A i K R r) :
    x ∈ K ∧ ¬ Starts A i (r⁻¹ * x) := by
  unfold leafGroup at hx
  induction hx using Subgroup.closure_induction_right with
  | one =>
    refine ⟨K.one_mem, ?_⟩
    have h : ¬ Starts A i 1 := by
      rintro ⟨w, hne, hw, he⟩
      exact hA.normalForm i w hne hw he
    simpa only [one_mul, mul_one] using avoid_other h ((A (!i)).inv_mem hr)
  | mul_right x _ y hy ih =>
    rcases hy with ⟨hy, hyk⟩ | ⟨t, ht, hrt, a, ha, hak, rfl⟩
    · refine ⟨K.mul_mem ih.1 hyk, ?_⟩
      rw [← mul_assoc]
      exact avoid_other ih.2 hy
    · exact retained hK hi ih ht hrt ha hak
  | mul_inv_cancel x _ y hy ih =>
    rcases hy with ⟨hy, hyk⟩ | ⟨t, ht, hrt, a, ha, hak, rfl⟩
    · refine ⟨K.mul_mem ih.1 (K.inv_mem hyk), ?_⟩
      rw [← mul_assoc]
      exact avoid_other ih.2 ((A (!i)).inv_mem hy)
    · rw [conj_inv]
      exact retained hK hi ih ht hrt ((A i).inv_mem ha) (K.inv_mem hak)

private lemma starts_power {a d : G} (ha : a ∈ A i) (hna : a ∉ A (!i))
    (hd : d ∈ A (!i)) (hnd : d ∉ A i) (n : ℕ) : Starts A i ((a * d) ^ (n + 1)) := by
  have hnd' : d ∉ A (!(!i)) := by simpa only [Bool.not_not] using hnd
  induction n with
  | zero =>
    rw [Nat.zero_add, pow_one]
    exact cons ha hna (single hd hnd')
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact cons ha hna (cons hd hnd' (by simpa only [Bool.not_not] using ih))

end LeafIndex

open LeafIndex in
/-- Omitting the leaf at r gives a subgroup of infinite index.
Use positive powers of the conjugate of the two-syllable word a(r⁻¹b). -/
theorem leaf_infinite {G : Type*} [Group G] {A : Bool → Subgroup G}
    (hA : ProperAmalgam A) (i : Bool) (K R : Subgroup G) [K.Normal]
    (hK : K ≤ R) (hi : A i ≤ R) {r b : G} (hr : r ∈ A (!i)) (hb : b ∈ A (!i))
    (hrb : r⁻¹ * b ∉ R) (ha : ∃ a ∈ A i, a ∈ K ∧ a ∉ A (!i)) :
    ¬ (leafGroup A i K R r).FiniteIndex := by
  intro hfin
  obtain ⟨a, ha, _, hna⟩ := ha
  obtain ⟨n, hn, _, hp⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero
    (r * (a * (r⁻¹ * b)) * r⁻¹)
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    have hx := avoid_other (avoid_leaf hA hK hi hr hp).2 hr
    rw [conj_pow, mul_assoc r _ r⁻¹, inv_mul_cancel_left, inv_mul_cancel_right] at hx
    exact hx (starts_power ha hna ((A (!i)).mul_mem ((A (!i)).inv_mem hr) hb)
      (fun h => hrb (hi h)) n)

end K196

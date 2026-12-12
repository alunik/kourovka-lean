import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform finite probability and the bounded-multiplicity permutation test. -/

namespace Caprace

noncomputable section

open scoped Classical

def uProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (∑ ω, if P ω then (1 : ℝ) else 0) / Fintype.card Ω

theorem uProb_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    uProb P = ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω := by
  unfold uProb
  rw [← Finset.sum_filter]
  simp

theorem uProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : uProb P ≤ uProb Q := by
  rw [uProb_card, uProb_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun ω _ => h ω))

theorem uProb_union_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    uProb (fun ω => P ω ∨ Q ω) ≤ uProb P + uProb Q := by
  unfold uProb
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases k : Q i <;> simp [h, k]

theorem uProb_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (P : Ω' → Prop) :
    uProb (fun ω => P (e ω)) = uProb P := by
  unfold uProb
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp (fun ω => if P ω then (1 : ℝ) else 0)


section Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exchange the final input with a new input.  The resulting permutation
determines both the old permutation and the chosen input. -/
theorem perm_fresh_count (B : Equiv.Perm α → Finset α)
    (x y : Equiv.Perm α → α) (k : ℕ)
    (hk : ∀ p, (B p).card ≤ k)
    (hs : ∀ p q : Equiv.Perm α, (∀ a ∈ B p, q a = p a) →
      x q = x p ∧ y q = y p) :
    (Finset.univ.filter (fun p : Equiv.Perm α => x p ∉ B p ∧ p (x p) = y p)).card *
        (Fintype.card α - k) ≤ Fintype.card (Equiv.Perm α) := by
  let G := Finset.univ.filter (fun p : Equiv.Perm α => x p ∉ B p ∧ p (x p) = y p)
  let S := G.sigma (fun p => Finset.univ \ B p)
  let T : (Σ _ : Equiv.Perm α, α) → Equiv.Perm α :=
    fun w => (Equiv.swap (x w.1) w.2).trans w.1
  have recover : ∀ w ∈ S, x (T w) = x w.1 ∧ (T w) w.2 = y (T w) := by
    rintro ⟨p, t⟩ hw
    obtain ⟨hp, ht⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hp).2
    have ht' : t ∉ B p := (Finset.mem_sdiff.mp ht).2
    have hh := hs p (T ⟨p,t⟩) (by
      intro a ha
      change p (Equiv.swap (x p) t a) = p a
      have h₁ : a ≠ x p := by intro e; subst a; exact hx ha
      have h₂ : a ≠ t := by intro e; subst a; exact ht' ha
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂])
    refine ⟨hh.1, ?_⟩
    rw [hh.2]
    change p (Equiv.swap (x p) t t) = y p
    simpa using hy
  have hinj : Set.InjOn T S := by
    rintro ⟨p,t⟩ hp ⟨r,u⟩ hr heq
    obtain ⟨hx, hy⟩ := recover ⟨p,t⟩ hp
    obtain ⟨hx', hy'⟩ := recover ⟨r,u⟩ hr
    rw [heq] at hx hy
    have ht : t = u := (T ⟨r,u⟩).injective (hy.trans hy'.symm)
    subst u
    have hpr : x p = x r := hx.symm.trans hx'
    have hh : p = r := by
      ext a
      have hh' := DFunLike.congr_fun heq (Equiv.swap (x p) t a)
      change p (Equiv.swap (x p) t (Equiv.swap (x p) t a)) =
        r (Equiv.swap (x r) t (Equiv.swap (x p) t a)) at hh'
      simpa [hpr] using hh'
    subst r
    rfl
  calc
    _ = ∑ _p ∈ G, (Fintype.card α - k) := by simp [G]
    _ ≤ S.card := by
      rw [show S = G.sigma (fun p => Finset.univ \ B p) by rfl, Finset.card_sigma]
      refine Finset.sum_le_sum (fun p _ => ?_)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      exact Nat.sub_le_sub_left (hk p) _
    _ ≤ (Finset.univ : Finset (Equiv.Perm α)).card :=
      Finset.card_le_card_of_injOn T (fun _ _ => Finset.mem_univ _) hinj
    _ = _ := Finset.card_univ


/-- Uniform probability bound after at most k already exposed edges. -/
theorem perm_fresh (B : Equiv.Perm α → Finset α)
    (x y : Equiv.Perm α → α) (k : ℕ)
    (hd : k < Fintype.card α)
    (hk : ∀ p, (B p).card ≤ k)
    (hs : ∀ p q : Equiv.Perm α, (∀ a ∈ B p, q a = p a) →
      x q = x p ∧ y q = y p) :
    uProb (fun p : Equiv.Perm α => x p ∉ B p ∧ p (x p) = y p) ≤
      1 / ((Fintype.card α : ℝ) - k) := by
  have hd' : (k : ℝ) < Fintype.card α := by exact_mod_cast hd
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm α) := by positivity
  have card' (P : Equiv.Perm α → Prop) [d : DecidablePred P] :
      uProb P = ((Finset.univ.filter P).card : ℝ) / Fintype.card (Equiv.Perm α) := by
    have he : d = fun i => Classical.propDecidable (P i) := Subsingleton.elim _ _
    subst d
    exact uProb_card P
  rw [card', div_le_div_iff₀ hc (sub_pos.mpr hd'), one_mul, ← Nat.cast_sub hd.le]
  exact_mod_cast perm_fresh_count B x y k hk hs

theorem perm_query (x y : α) (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => p x = y) ≤ 1 / ((Fintype.card α : ℝ) - 2) := by
  simpa using perm_fresh (α := α) (fun _ => ∅) (fun _ => x) (fun _ => y) 2 hd
    (by simp) (by intros; exact ⟨rfl,rfl⟩)

def oracle (rev : Bool) (p : Equiv.Perm α) : Equiv.Perm α := if rev then p.symm else p

omit [Fintype α] [DecidableEq α] in
@[simp] theorem oracle_false (p : Equiv.Perm α) : oracle false p = p := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem oracle_true (p : Equiv.Perm α) : oracle true p = p.symm := rfl

theorem oracle_query (b : Bool) (x y : α) (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => oracle b p x = y) ≤ 1 / ((Fintype.card α : ℝ) - 2) := by
  cases b
  · exact perm_query x y hd
  · have hh := uProb_equiv (Equiv.inv (Equiv.Perm α)) (fun p : Equiv.Perm α => p x = y)
    exact hh.le.trans (perm_query x y hd)

/-- Domain point of the underlying positive edge. -/
def source (b : Bool) (p : Equiv.Perm α) (x : α) : α := if b then p.symm x else x

omit [Fintype α] [DecidableEq α] in
theorem oracle_agree (b : Bool) (p q : Equiv.Perm α) (x : α)
    (h : q (source b p x) = p (source b p x)) : oracle b q x = oracle b p x := by
  cases b
  · exact h
  · change q (p.symm x) = p (p.symm x) at h
    simp at h
    exact q.symm_apply_eq.mpr h.symm


theorem oracle_fresh_two (a : Bool) (x : α) (f g : Equiv.Perm α) (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => p (f (oracle a p x)) = g (oracle a p x)) ≤
        3 * (1 / ((Fintype.card α : ℝ) - 2)) := by
  let F : Equiv.Perm α → Prop := fun p =>
    f (oracle a p x) ∉ ({source a p x} : Finset α) ∧ p (f (oracle a p x)) = g (oracle a p x)
  have hF : uProb F ≤ 1 / ((Fintype.card α : ℝ) - 2) := by
    refine perm_fresh (fun p => {source a p x}) (fun p => f (oracle a p x))
      (fun p => g (oracle a p x)) 2 hd (by simp) ?_
    intro p q hh
    have h := oracle_agree a p q x (hh _ (by simp))
    rw [h]
    exact ⟨rfl, rfl⟩
  let P : Equiv.Perm α → Prop := fun p => oracle a p x = f.symm x
  let Q : Equiv.Perm α → Prop := fun p => oracle a p x = g.symm x
  have hP : uProb P ≤ 1 / ((Fintype.card α : ℝ) - 2) := oracle_query a x _ hd
  have hQ : uProb Q ≤ 1 / ((Fintype.card α : ℝ) - 2) := oracle_query a x _ hd
  refine (uProb_mono (Q := fun p => F p ∨ P p ∨ Q p) ?_).trans ?_
  · intro p he
    by_cases h : f (oracle a p x) = source a p x
    · right
      cases a
      · exact Or.inl (f.eq_symm_apply.mpr h)
      · right
        apply g.eq_symm_apply.mpr
        rw [← he, h]
        exact p.apply_symm_apply x
    · exact Or.inl ⟨by simpa using h, he⟩
  · have hh := uProb_union_le F (fun p => P p ∨ Q p)
    have hh' := uProb_union_le P Q
    linarith

theorem oracle_two (a b : Bool) (x : α) (f g : Equiv.Perm α) (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => oracle b p (f (oracle a p x)) = g (oracle a p x)) ≤
        3 * (1 / ((Fintype.card α : ℝ) - 2)) := by
  cases b
  · exact oracle_fresh_two a x f g hd
  · rw [← uProb_equiv (Equiv.inv (Equiv.Perm α))]
    cases a
    · exact oracle_fresh_two true x f g hd
    · exact oracle_fresh_two false x f g hd



theorem oracle_fresh_three (a b : Bool) (x y : α) (f g : Equiv.Perm α) (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => p (g (oracle b p (f (oracle a p x)))) = y) ≤
        10 / ((Fintype.card α : ℝ) - 2) := by
  let s := fun p : Equiv.Perm α => oracle a p x
  let t := fun p : Equiv.Perm α => f (s p)
  let u := fun p : Equiv.Perm α => oracle b p (t p)
  let B := fun p : Equiv.Perm α => ({source a p x, source b p (t p)} : Finset α)
  let F := fun p : Equiv.Perm α => g (u p) ∉ B p ∧ p (g (u p)) = y
  let P := fun p : Equiv.Perm α => s p = y
  let Q := fun p : Equiv.Perm α => s p = f.symm y
  let R := fun p : Equiv.Perm α => u p = g.symm (s p)
  let S := fun p : Equiv.Perm α => u p = g.symm (t p)
  let δ := 1 / ((Fintype.card α : ℝ) - 2)
  have hF : uProb F ≤ δ := by
    refine perm_fresh B (fun p => g (u p)) (fun _ => y) 2 hd ?_ ?_
    · intro p
      exact (Finset.card_insert_le _ _).trans (by simp)
    intro p q hh
    have hs : s q = s p := oracle_agree a p q x (hh _ (by simp [B]))
    have ht : t q = t p := congrArg f hs
    have hu : u q = u p := by
      dsimp only [u]
      rw [ht]
      exact oracle_agree b p q (t p) (hh _ (by simp [B]))
    exact ⟨congrArg g hu, rfl⟩
  have hP : uProb P ≤ δ := oracle_query a x _ hd
  have hQ : uProb Q ≤ δ := oracle_query a x _ hd
  have hR : uProb R ≤ 3 * δ := oracle_two a b x f g.symm hd
  have hS : uProb S ≤ 3 * δ := oracle_two a b x f (f.trans g.symm) hd
  refine (uProb_mono (Q := fun p => F p ∨ P p ∨ Q p ∨ R p ∨ S p) ?_).trans ?_
  · intro p he
    change p (g (u p)) = y at he
    by_cases hw : g (u p) ∈ B p
    · rcases Finset.mem_insert.mp hw with h | h
      · cases a
        · exact Or.inr (Or.inl (by rw [h] at he; exact he))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (g.eq_symm_apply.mpr h))))
      · have h' := Finset.mem_singleton.mp h
        cases b
        · exact Or.inr (Or.inr (Or.inr (Or.inr (g.eq_symm_apply.mpr h'))))
        · rw [h'] at he
          change p (p.symm (t p)) = y at he
          rw [p.apply_symm_apply] at he
          exact Or.inr (Or.inr (Or.inl (f.eq_symm_apply.mpr he)))
    · exact Or.inl ⟨hw, he⟩
  · have h₁ := uProb_union_le F (fun p => P p ∨ Q p ∨ R p ∨ S p)
    have h₂ := uProb_union_le P (fun p => Q p ∨ R p ∨ S p)
    have h₃ := uProb_union_le Q (fun p => R p ∨ S p)
    have h₄ := uProb_union_le R S
    have hδ : 0 ≤ δ := by
      have h : (2 : ℝ) < Fintype.card α := by exact_mod_cast hd
      dsimp [δ]
      positivity
    rw [show 10 / ((Fintype.card α : ℝ) - 2) = 10 * δ by unfold δ; rw [← mul_div_assoc, mul_one]]
    linarith

theorem oracle_three (a b c : Bool) (x y : α) (f g : Equiv.Perm α)
    (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => oracle c p (g (oracle b p (f (oracle a p x)))) = y) ≤
        10 / ((Fintype.card α : ℝ) - 2) := by
  cases c
  · exact oracle_fresh_three a b x y f g hd
  · rw [← uProb_equiv (Equiv.inv (Equiv.Perm α))]
    cases a <;> cases b
    · exact oracle_fresh_three true true x y f g hd
    · exact oracle_fresh_three true false x y f g hd
    · exact oracle_fresh_three false true x y f g hd
    · exact oracle_fresh_three false false x y f g hd


/-- In the double-query case an inverse repetition can be controlled by the
fraction of fixed points of the intervening permutation. -/
theorem oracle_pair_forward (a : Bool) (x y : α) (f : Equiv.Perm α)
    (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => p (f (oracle a p x)) = y) ≤
      2 * (1 / ((Fintype.card α : ℝ) - 2)) +
        uProb (fun p : Equiv.Perm α => f (oracle a p x) = oracle a p x) := by
  let F : Equiv.Perm α → Prop := fun p =>
    f (oracle a p x) ∉ ({source a p x} : Finset α) ∧ p (f (oracle a p x)) = y
  let P : Equiv.Perm α → Prop := fun p => oracle a p x = f.symm x
  let Q : Equiv.Perm α → Prop := fun p => f (oracle a p x) = oracle a p x
  have hF : uProb F ≤ 1 / ((Fintype.card α : ℝ) - 2) := by
    refine perm_fresh (fun p => {source a p x}) (fun p => f (oracle a p x))
      (fun _ => y) 2 hd (by simp) ?_
    intro p q hh
    exact ⟨congrArg f (oracle_agree a p q x (hh _ (by simp))), rfl⟩
  have hP : uProb P ≤ 1 / ((Fintype.card α : ℝ) - 2) := oracle_query a x _ hd
  refine (uProb_mono (Q := fun p => F p ∨ P p ∨ Q p) ?_).trans ?_
  · intro p he
    by_cases h : f (oracle a p x) = source a p x
    · right
      cases a
      · exact Or.inl (f.eq_symm_apply.mpr h)
      · exact Or.inr h
    · exact Or.inl ⟨by simpa using h, he⟩
  · have hh := uProb_union_le F (fun p => P p ∨ Q p)
    have hh' := uProb_union_le P Q
    change _ ≤ 2 * _ + uProb Q
    linarith

theorem oracle_pair (a b : Bool) (x y : α) (f : Equiv.Perm α)
    (hd : 2 < Fintype.card α) :
    uProb (fun p : Equiv.Perm α => oracle b p (f (oracle a p x)) = y) ≤
      2 * (1 / ((Fintype.card α : ℝ) - 2)) +
        uProb (fun p : Equiv.Perm α => f (oracle a p x) = oracle a p x) := by
  cases b
  · exact oracle_pair_forward a x y f hd
  · rw [← uProb_equiv (Equiv.inv (Equiv.Perm α)),
      ← uProb_equiv (Equiv.inv (Equiv.Perm α)) (fun p => f (oracle a p x) = oracle a p x)]
    cases a
    · exact oracle_pair_forward true x y f hd
    · exact oracle_pair_forward false x y f hd

/-- Binomial switching with no already exposed edges has the sharp denominator. -/
theorem oracle_query_sharp (b : Bool) (x y : α) :
    uProb (fun p : Equiv.Perm α => oracle b p x = y) ≤
        1 / (Fintype.card α : ℝ) := by
  have hx : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hp : uProb (fun p : Equiv.Perm α => p x = y) ≤ 1 / (Fintype.card α : ℝ) := by
    simpa using perm_fresh (α := α) (fun _ => ∅) (fun _ => x) (fun _ => y) 0 hx
      (by simp) (by intros; exact ⟨rfl,rfl⟩)
  cases b
  · exact hp
  · rw [← uProb_equiv (Equiv.inv (Equiv.Perm α))]
    exact hp

end Perm
end
end Caprace

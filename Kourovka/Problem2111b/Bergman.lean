import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The finitary symmetric group is not a countable ultraproduct image

Kourovka 21.11(b), George M. Bergman, Question 18(ii).
The four-point construction is in `correction_spec`. The lifting argument
is the diagonal of Corson, Lemma 11, with several coefficients per word.
-/

set_option autoImplicit false
universe u v w

namespace Bergman
open Equiv

def turn {H : Type*} [Group H] (x a : H) := x * a * x⁻¹

def correction {H : Type*} [Group H] (b d t : H) := turn (turn t b) d * d⁻¹

section FourPoints

variable {X : Type*} [DecidableEq X]

theorem turn_swap (x : Perm X) (a b : X) :
    turn x (swap a b) = swap (x a) (x b) :=
  (swap_apply_apply x a b).symm

omit [DecidableEq X] in
theorem turn_mul (x y t : Perm X) :
    turn (x * y) t = turn x (turn y t) := by
  simp only [turn, mul_inv_rev, mul_assoc]

/-- A transposition sending one named point to a different one is determined. -/
theorem recognize {i j p q : X} (hij : i ≠ j) (h : swap p q i = j) :
    swap p q = swap i j := by
  have hne : swap p q i ≠ i := h ▸ hij.symm
  rcases eq_or_eq_of_swap_apply_ne_self hne with hi | hi
  · subst p
    rw [swap_apply_left] at h
    rw [h]
  · subst q
    rw [swap_apply_right] at h
    rw [h, swap_comm]

/-- A crossing transposition (i j) joins the two pairs (i i') and (j j').
The correction sends it by conjugation to the first pair. -/
theorem crossing {i i' j j' : X}
    (hii : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj : j ≠ j') :
    let r := correction (swap i i') (swap j j') (swap i j)
    (∀ z, z ≠ i → z ≠ i' → z ≠ j → z ≠ j' → r z = z) ∧
      turn r (swap i j) = swap i i' := by
  have hr : correction (swap i i') (swap j j') (swap i j) =
      swap i' j' * swap j j' := by
    rw [correction, turn_swap (swap i j) i i', swap_apply_left,
      swap_apply_of_ne_of_ne hii.symm hi'j, turn_swap, swap_apply_left,
      swap_apply_of_ne_of_ne hjj.symm hi'j'.symm, swap_inv]
  dsimp only
  rw [hr]
  constructor
  · intro z _ hzi' hzj hzj'
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzj hzj',
      swap_apply_of_ne_of_ne hzi' hzj']
  · rw [turn_swap, Perm.mul_apply, swap_apply_of_ne_of_ne hij hij',
      swap_apply_of_ne_of_ne hii hij', Perm.mul_apply, swap_apply_left, swap_apply_right]

/-- The correction acts within the four-point block. Conjugation by it
cannot send any transposition t to the selected crossing (a c). -/
theorem correction_spec {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (p q : X) :
    let t := swap p q
    let r := correction (swap a b) (swap c d) t
    (∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → r z = z) ∧
      turn r t ≠ swap a c := by
  dsimp only
  have hdiff : swap a b ≠ swap a c := by
    intro h
    exact hbc (by simpa using congrArg (fun f : Perm X => f a) h)
  by_cases h₁ : swap p q a = c
  · rw [recognize hac h₁]
    obtain ⟨hr, ht⟩ := crossing hab hac had hbc hbd hcd
    exact ⟨hr, ht.trans_ne hdiff⟩
  by_cases h₂ : swap p q a = d
  · rw [recognize had h₂]
    obtain ⟨hr, ht⟩ := crossing hab had hac hbd hbc hcd.symm
    rw [swap_comm d c] at hr ht
    exact ⟨fun z ha hb hc hd => hr z ha hb hd hc, ht.trans_ne hdiff⟩
  by_cases h₃ : swap p q b = c
  · rw [recognize hbc h₃]
    obtain ⟨hr, ht⟩ := crossing hab.symm hbc hbd hac had hcd
    rw [swap_comm b a] at hr ht
    exact ⟨fun z ha hb hc hd => hr z hb ha hc hd, ht.trans_ne hdiff⟩
  by_cases h₄ : swap p q b = d
  · rw [recognize hbd h₄]
    obtain ⟨hr, ht⟩ := crossing hab.symm hbd hbc had hac hcd.symm
    rw [swap_comm b a, swap_comm d c] at hr ht
    exact ⟨fun z ha hb hc hd => hr z hb ha hd hc, ht.trans_ne hdiff⟩
  have hr : correction (swap a b) (swap c d) (swap p q) = 1 := by
    rw [correction, turn_swap, turn_swap, swap_apply_of_ne_of_ne (Ne.symm h₁) (Ne.symm h₃),
      swap_apply_of_ne_of_ne (Ne.symm h₂) (Ne.symm h₄), mul_inv_cancel]
  rw [hr]
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  simp only [turn, one_mul, inv_one, mul_one]
  intro h
  exact h₁ (h ▸ swap_apply_left a c)

end FourPoints

section Blocks

variable {X : Type*} [DecidableEq X]

/-- Disjoint blocks are indexed by the first coordinate. -/
def pair (e : ℕ × Fin 4 ↪ X) (i j : Fin 4) (n : ℕ) : Perm X :=
  swap (e (n,i)) (e (n,j))

theorem pair_finite (e : ℕ × Fin 4 ↪ X) (i j : Fin 4) (n : ℕ) :
    Set.Finite {x : X | pair e i j n x ≠ x} := by
  apply ((Set.finite_singleton (e (n,j))).insert (e (n,i))).subset
  intro x hx
  exact eq_or_eq_of_swap_apply_ne_self hx

/-- If y₀ fixes the two test points on block n, then each yₖ with k ≤ n
fixes them as well. On block n this contradicts the correction lemma. -/
theorem no_chain (e : ℕ × Fin 4 ↪ X) (y : ℕ → Perm X)
    (hfin : Set.Finite {x : X | y 0 x ≠ x})
    (hy : ∀ k, y k = correction (pair e 0 1 k) (pair e 2 3 k)
        (turn (y (k+1)) (pair e 0 2 k)) * y (k+1)) : False := by
  let r (k : ℕ) := correction (pair e 0 1 k) (pair e 2 3 k)
    (turn (y (k+1)) (pair e 0 2 k))
  have spec (k : ℕ) :
      (∀ z, z ≠ e (k,0) → z ≠ e (k,1) → z ≠ e (k,2) → z ≠ e (k,3) → r k z = z) ∧
        turn (y k) (pair e 0 2 k) ≠ pair e 0 2 k := by
    rw [hy k, turn_mul]
    unfold r pair
    rw [turn_swap (y (k+1))]
    apply correction_spec <;> simp
  let col (i : Fin 4) : ℕ ↪ X :=
    ⟨fun n => e (n,i), fun _ _ h => congrArg Prod.fst (e.injective h)⟩
  obtain ⟨n, hn⟩ := ((hfin.preimage_embedding (col 0)).union
    (hfin.preimage_embedding (col 2))).exists_notMem
  have hfix (i : Fin 4) (hi : i = 0 ∨ i = 2) (k : ℕ) (hk : k ≤ n) :
      y k (e (n,i)) = e (n,i) := by
    induction k with
    | zero =>
      by_contra h
      apply hn
      rcases hi with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    | succ k ih =>
      have hne : n ≠ k := (Nat.lt_of_succ_le hk).ne'
      have hout (j : Fin 4) : e (n,i) ≠ e (k,j) :=
        fun h => hne (congrArg Prod.fst (e.injective h))
      apply (r k).injective
      rw [(spec k).1 _ (hout 0) (hout 1) (hout 2) (hout 3)]
      change (r k * y (k+1)) (e (n,i)) = _
      rw [show r k * y (k+1) = y k from (hy k).symm]
      exact ih (Nat.le_of_succ_le hk)
  apply (spec n).2
  rw [pair, turn_swap, hfix 0 (.inl rfl) n le_rfl, hfix 2 (.inr rfl) n le_rfl]

end Blocks

/-- Lift the coefficients to the product and solve arbitrarily long finite
initial segments at the coordinates. Each fixed equation then holds in the
ultraproduct and hence in the image. -/
theorem build_chain {ι : Type u} [Countable ι] (U : Ultrafilter ι)
    (hU : ∀ i : ι, U ≠ pure i) (G : ι → Type v) [∀ i, Group (G i)]
    {H : Type w} [Group H] (φ : Filter.Product U.toFilter G → H)
    (hm : ∀ f g : (i : ι) → G i, φ (f * g) = φ f * φ g)
    (b d c : ℕ → H) (hb : ∀ n, b n ∈ Set.range φ)
    (hd : ∀ n, d n ∈ Set.range φ) (hc : ∀ n, c n ∈ Set.range φ) :
    ∃ y : ℕ → H, (∀ n, y n ∈ Set.range φ) ∧
      ∀ n, y n = correction (b n) (d n) (turn (y (n+1)) (c n)) * y (n+1) := by
  obtain ⟨depth, inj⟩ := Countable.exists_injective_nat ι
  have large (n : ℕ) : ∀ᶠ i in U.toFilter, n ≤ depth i := by
    have hu : U.toFilter ≤ Filter.cofinite := U.le_cofinite_or_eq_pure.resolve_right (by
      rintro ⟨i, hi⟩
      exact hU i hi)
    have hf := (Set.finite_lt_nat n).preimage inj.injOn
    exact (hf.eventually_cofinite_notMem.mono fun _ hi => Nat.le_of_not_gt hi).filter_mono hu
  let ψ : ((i : ι) → G i) →* H := MonoidHom.mk' (fun f => φ f) hm
  have liftCoeff (a : ℕ → H) (ha : ∀ n, a n ∈ Set.range φ) :
      ∃ A : ℕ → (i : ι) → G i, ∀ n, ψ (A n) = a n := by
    refine Classical.axiomOfChoice (β := fun _ : ℕ => (i : ι) → G i)
      (r := fun n f => ψ f = a n) ?_
    intro n
    obtain ⟨q, hq⟩ := ha n
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    exact ⟨f, hq⟩
  obtain ⟨B, hB⟩ := liftCoeff b hb
  obtain ⟨D, hD⟩ := liftCoeff d hd
  obtain ⟨C, hC⟩ := liftCoeff c hc
  let step (n : ℕ) (x : (i : ι) → G i) :=
    correction (B n) (D n) (turn x (C n)) * x
  -- The first argument counts the number of equations still to be imposed.
  let chain : ℕ → ℕ → (i : ι) → G i :=
    Nat.rec (motive := fun _ => ℕ → (i : ι) → G i) (fun _ => 1)
      (fun _ tail n => step n (tail (n + 1)))
  let z (n : ℕ) (i : ι) := chain ((depth i).succ - n) n i
  refine ⟨fun n => ψ (z n), fun n => ⟨z n, rfl⟩, ?_⟩
  intro n
  have hstep : ψ (z n) = ψ (step n (z (n+1))) := by
    apply congrArg φ
    apply Quotient.sound
    apply (large n).mono
    intro i hi
    change chain ((depth i).succ - n) n i = step n (z (n+1)) i
    rw [Nat.succ_sub hi, ← Nat.succ_sub_succ (depth i) n]
    rfl
  apply hstep.trans
  simp only [step, correction, turn, map_mul, map_inv, hB, hD, hC]


/-- Negative answer to Kourovka 21.11(b). The domain is the dependent
ultraproduct. Multiplicativity is stated on representatives. Equality of
the range with the finite-support permutations expresses surjectivity
onto the finitary symmetric group and excludes other image elements. -/
theorem kourovka_21_11b {ι : Type u} [Countable ι] (U : Ultrafilter ι)
    (hU : ∀ i : ι, U ≠ pure i) (G : ι → Type v) [∀ i, Group (G i)]
    (X : Type w) [Infinite X] :
    ¬ ∃ φ : Filter.Product U.toFilter G → Equiv.Perm X,
      (∀ f g : (i : ι) → G i, φ (f * g) = φ f * φ g) ∧
      Set.range φ = {p : Equiv.Perm X | Set.Finite {x : X | p x ≠ x}} := by
  classical
  rintro ⟨φ, hm, hr⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℕ × Fin 4)
  let e : ℕ × Fin 4 ↪ X := (Function.Embedding.mk f hf).trans (Infinite.natEmbedding X)
  have hp (i j : Fin 4) (n : ℕ) : pair e i j n ∈ Set.range φ := by
    rw [hr]
    exact pair_finite e i j n
  obtain ⟨y, hmem, hy⟩ := build_chain U hU G φ hm
    (pair e 0 1) (pair e 2 3) (pair e 0 2) (hp 0 1) (hp 2 3) (hp 0 2)
  have h0 := hmem 0
  rw [hr] at h0
  exact no_chain e y h0 hy

end Bergman

import K2085.RegularOdd
import K2085.RegularWord
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
noncomputable section
namespace K2085.Regular

open FreeGroup

variable {α G : Type} {w : Word α}

private theorem odd_detect [Fintype α] {I : Type} [Fintype I] (z : I → FreeGroup α) :
    ∃ G : Type, ∃ _ : Group G, ∃ _ : Fintype G, Odd (Fintype.card G) ∧
    ∃ f : FreeGroup α →* G, ∀ i, z i ≠ 1 → f (z i) ≠ 1 := by
  classical
  let len := fun i => (z i).toWord.length
  obtain ⟨G, gG, ft, ho, f, hf⟩ := odd_short (α := α) (Finset.univ.sup len)
  refine ⟨G, gG, ft, ho, f, fun i hi => ?_⟩
  have hl : len i ≤ Finset.univ.sup len := Finset.le_sup (f := len) (Finset.mem_univ i)
  have h := hf (z i).toWord isReduced_toWord (toWord_eq_nil_iff.not.mpr hi) hl
  rwa [mk_toWord] at h

structure Separates (w : Word α) (N : ℕ) [Group G] (f : FreeGroup α →* G) : Prop where
  long : ∀ n : ℕ, n ≤ N → f (mk w) ^ (n + 1) ≠ 1
  apart : ∀ i j : Phase w, (rhs w i).1 = (rhs w j).1 → i ≠ j →
    ∀ n : ℕ, n ≤ N →
    ¬ Commute (f (mk (turnWord w i)) ^ (n + 1)) (f (mk (turnWord w j)))

private def test (w : Word α) (N : ℕ) (e : Fin (N + 1) × Option (Phase w × Phase w)) :
    FreeGroup α :=
  match e.2 with
  | none => mk w ^ (e.1.val + 1)
  | some (i,j) =>
    let a := mk (turnWord w i) ^ (e.1.val + 1)
    let b := mk (turnWord w j)
    (a * b)⁻¹ * (b * a)

theorem separating_group [Fintype α] (w : Word α) (hne : w ≠ [])
    (hcy : IsCyclicallyReduced w) (hroot : RootFree (mk w)) (N : ℕ) :
    ∃ G : Type, ∃ _ : Group G, ∃ _ : Fintype G, Odd (Fintype.card G) ∧
    ∃ f : FreeGroup α →* G, Separates w N f := by
  classical
  obtain ⟨G, gG, ft, ho, f, hf⟩ := odd_detect (test w N)
  refine ⟨G, gG, ft, ho, f, ?_, ?_⟩
  · intro n hn
    have h : mk w ≠ 1 := by
      intro he
      have h' := congrArg FreeGroup.toWord he
      rw [toWord_mk, hcy.1.reduce_eq, toWord_one] at h'
      exact hne h'
    have hc := hf (⟨n, Nat.lt_succ_of_le hn⟩, none)
    change mk w ^ (n+1) ≠ 1 → f (mk w ^ (n+1)) ≠ 1 at hc
    rw [map_pow] at hc
    apply hc
    intro e
    apply h
    apply pow_left_injective (Nat.succ_ne_zero n)
    simpa only [one_pow] using e
  · intro i j hj hij n hn he
    let a := mk (turnWord w i) ^ (n+1)
    let b := mk (turnWord w j)
    have hc := hf (⟨n, Nat.lt_succ_of_le hn⟩, some (i,j))
    change (a * b)⁻¹ * (b * a) ≠ 1 → f ((a * b)⁻¹ * (b * a)) ≠ 1 at hc
    apply hc
    · intro h
      exact turn_separate hcy hroot i j hj hij n (inv_mul_eq_one.mp h)
    rw [_root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_mul, inv_mul_eq_one]
    unfold a b
    rw [map_pow]
    exact he.eq

end K2085.Regular

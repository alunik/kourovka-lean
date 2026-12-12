import ProdMin.StrongBase
import Mathlib.Data.Finset.Image
import Mathlib.Basic.Countable.Basic

noncomputable section
namespace ProdMin.Strong

abbrev Key := Σ n : ℕ, (Fin n → Bool) × ℕ

variable {K : Type}

def bits (b : K ↪ (ℕ → Bool)) (n : ℕ) (x : K) : Fin n → Bool :=
  fun j => b x j

lemma bits_mono (b : K ↪ (ℕ → Bool)) {n m : ℕ} {x y : K} (h : n ≤ m)
    (he : bits b m x = bits b m y) : bits b n x = bits b n y :=
  funext fun j => congrFun he ⟨j, j.isLt.trans_le h⟩

lemma bitDiff (b : K ↪ (ℕ → Bool)) {x y : K} (h : x ≠ y) :
    ∃ n, b x n ≠ b y n := by
  by_contra! hh
  exact h (b.injective (funext hh))

open Classical in
def delta (b : K ↪ (ℕ → Bool)) (x y : K) : ℕ :=
  if h : x ≠ y then Nat.find (bitDiff b h) else 0

lemma le_delta (b : K ↪ (ℕ → Bool)) {x y : K} (h : x ≠ y) {n : ℕ} :
    n ≤ delta b x y ↔ bits b n x = bits b n y := by
  classical
  unfold delta
  rw [dite_eq_left h]
  constructor
  · intro hn
    funext j
    exact of_not_not (Nat.find_min (bitDiff b h) (j.isLt.trans_le hn))
  · intro he
    by_contra! ht
    exact Nat.find_spec (bitDiff b h) (congrFun he ⟨_,ht⟩)

def Separated (b : K ↪ (ℕ → Bool)) (T : Finset K) (n : ℕ) : Prop :=
  ∀ a ∈ T, ∀ a' ∈ T, bits b n a = bits b n a' → a = a'

def Diag [LinearOrder K] (b : K ↪ (ℕ → Bool)) (d : K → K → Key) : Prop :=
  ∀ (T : K → Finset K) (k : K → ℕ), (∀ i, i ∈ T i) →
    ∃ i j n, i < j ∧ bits b n i = bits b n j ∧ Separated b (T i) n ∧
      Separated b (T j) n ∧ ∀ a ∈ T i, ∀ a' ∈ T j, a ≠ a' →
        bits b n a = bits b n a' → a < a' ∧ d a a' = ⟨n,bits b n i,k i⟩

end ProdMin.Strong

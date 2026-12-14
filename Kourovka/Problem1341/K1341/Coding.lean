import K1341.Interpret
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Set.Image

/-!
# Coding natural numbers and ternary relations

The three coordinates occupy disjoint bits in blocks of three. We recover
the low block, shift the remaining indices down one step, and iterate.
-/

namespace K1341

def index (n : ℕ) : ℤ := (8 : ℤ) ^ n

def triple (x y z : ℕ) : ℤ := index x + 2 * index y + 4 * index z

def samples (R : ℕ → ℕ → ℕ → ℕ → Prop) (i : ℕ) : Set ℤ :=
  if i = 0 then Set.range index else {u | ∃ x y z, R (i - 1) x y z ∧ u = triple x y z}

private def lowBit (n : ℕ) : ℤ := if n = 0 then 1 else 0

private theorem lowBit_bounds (n : ℕ) : 0 ≤ lowBit n ∧ lowBit n ≤ 1 := by
  unfold lowBit
  split <;> omega

private theorem lowBit_eq {x y : ℕ} (h : lowBit x = lowBit y) : x = 0 ↔ y = 0 := by
  unfold lowBit at h
  split at h <;> split at h <;> omega

private theorem index_shift (n : ℕ) : index n = 8 * index (n - 1) - 7 * lowBit n := by
  cases n with
  | zero => decide
  | succ n => simp [index, lowBit, pow_succ', mul_comm]

private theorem triple_shift (x y z : ℕ) :
    triple x y z = 8 * triple (x - 1) (y - 1) (z - 1) -
      7 * (lowBit x + 2 * lowBit y + 4 * lowBit z) := by
  unfold triple
  rw [index_shift x, index_shift y, index_shift z]
  omega

private theorem lowBlock {x y z u v w : ℕ} (h : triple x y z = triple u v w) :
    (x = 0 ↔ u = 0) ∧ (y = 0 ↔ v = 0) ∧ (z = 0 ↔ w = 0) ∧
    triple (x - 1) (y - 1) (z - 1) = triple (u - 1) (v - 1) (w - 1) := by
  rw [triple_shift x, triple_shift u] at h
  have hx := lowBit_bounds x
  have hy := lowBit_bounds y
  have hz := lowBit_bounds z
  have hu := lowBit_bounds u
  have hv := lowBit_bounds v
  have hw := lowBit_bounds w
  have hb : lowBit x + 2 * lowBit y + 4 * lowBit z =
      lowBit u + 2 * lowBit v + 4 * lowBit w := by omega
  refine ⟨lowBit_eq ?_, lowBit_eq ?_, lowBit_eq ?_, ?_⟩ <;> omega

private theorem coord_le (n : ℕ) {x y z u v w : ℕ} (h : triple x y z = triple u v w) :
    (x ≤ n ↔ u ≤ n) ∧ (y ≤ n ↔ v ≤ n) ∧ (z ≤ n ↔ w ≤ n) := by
  induction n generalizing x y z u v w with
  | zero =>
    obtain ⟨hx,hy,hz,_⟩ := lowBlock h
    omega
  | succ n ih =>
    have := ih (lowBlock h).2.2.2
    omega

theorem triple_inj {x y z u v w : ℕ} (h : triple x y z = triple u v w) :
    x = u ∧ y = v ∧ z = w := by
  exact ⟨le_antisymm ((coord_le u h).1.mpr le_rfl) ((coord_le x h).1.mp le_rfl),
    le_antisymm ((coord_le v h).2.1.mpr le_rfl) ((coord_le y h).2.1.mp le_rfl),
    le_antisymm ((coord_le w h).2.2.mpr le_rfl) ((coord_le z h).2.2.mp le_rfl)⟩

theorem index_inj : Function.Injective index := by
  intro x y h
  have h' : triple x 0 0 = triple y 0 0 := by rw [triple, triple, h]
  exact (triple_inj h').1

variable {G : Type} [Group G] {a b : G} {c : ℕ → G}
  {R : ℕ → ℕ → ℕ → ℕ → Prop}

theorem value_eq_zpow (a : G) (n : ℕ) : value a n = a ^ index n := by
  have h : index n = ((8 : ℕ) ^ n : ℕ) := by simp [index]
  rw [h, zpow_natCast]
  rfl

theorem domain_iff (h : Realizes (samples R) a b c) (x : G) :
    Domain a b (c 0) x ↔ ∃ n : ℕ, x = value a n := by
  constructor
  · rintro ⟨hx,hm⟩
    obtain ⟨m,rfl⟩ := h.2.1 x hx
    have hs : m ∈ Set.range index := by simpa [samples] using (h.2.2 0 m).mp hm
    obtain ⟨n,rfl⟩ := hs
    exact ⟨n, (value_eq_zpow a n).symm⟩
  · rintro ⟨n,rfl⟩
    refine ⟨(pow_succ a _).symm.trans (pow_succ' a _), ?_⟩
    rw [value_eq_zpow, h.2.2]
    exact show index n ∈ Set.range index from ⟨n, rfl⟩

theorem rel_iff (h : Realizes (samples R) a b c) (i x y z : ℕ) :
    Rel b (c (i+1)) (value a x) (value a y) (value a z) ↔ R i x y z := by
  have e : value a x * value a y ^ 2 * value a z ^ 4 = a ^ triple x y z := by
    simp only [value_eq_zpow, triple, zpow_add]
    rw [mul_comm (2 : ℤ), mul_comm (4 : ℤ), zpow_mul, zpow_mul]
    simp
  unfold Rel
  dsimp only
  rw [e, h.2.2]
  simp only [samples, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u,v,w,hr,ht⟩
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj ht
    exact hr
  · exact fun hr => ⟨x,y,z,hr,rfl⟩

end K1341

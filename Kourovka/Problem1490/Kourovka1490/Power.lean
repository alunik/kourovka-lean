import Mathlib

/-!
# Ordered binomial sums for the obstruction in degree p

Each list in a pattern groups the exponents on one of the distinct positions
that occur in a bracket. The outside sum chooses the largest position first.
Finite differences avoid both division by factorials and interpolation over
an infinite field.
-/

namespace Kourovka1490.Power

open Finset

section Differences

variable {A : Type*} [AddCommGroup A]

def diff (f : ℕ → A) (i : ℕ) : A := f (i+1) - f i

def Degree : ℕ → (ℕ → A) → Prop
  | 0, f => ∀ i, f (i+1) = f i
  | d+1, f => Degree d (diff f)

def coeff (f : ℕ → A) (n : ℕ) : A :=
  match n with
  | 0 => f 0
  | k+1 => coeff (diff f) k

theorem degree_add {d : ℕ} {f g : ℕ → A} (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun i => f i + g i) := by
  induction d generalizing f g with
  | zero =>
    change ∀ i, f (i+1) + g (i+1) = f i + g i
    intro i
    rw [hf i, hg i]
  | succ d ih =>
    change Degree d (diff _)
    have e : diff (fun i => f i + g i) = fun i => diff f i + diff g i := by
      funext i
      dsimp [diff]
      abel
    rw [e]
    exact ih hf hg

theorem degree_shift {d : ℕ} {f : ℕ → A} (hf : Degree d f) :
    Degree d (fun i => f (i+1)) := by
  induction d generalizing f with
  | zero => exact fun i => hf (i+1)
  | succ d ih => exact ih (f := diff f) hf

theorem degree_sum {d : ℕ} {f : ℕ → A} (hf : Degree d f) :
    Degree (d+1) (fun n => ∑ i ∈ range n, f i) := by
  change Degree d (diff _)
  have e : diff (fun n => ∑ i ∈ range n, f i) = f := by
    funext n
    simp [diff, sum_range_succ]
  rwa [e]

theorem telescope (f : ℕ → A) (n : ℕ) :
    f n = f 0 + ∑ i ∈ range n, diff f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    dsimp [diff]
    abel

theorem hockey (n k : ℕ) : ∑ i ∈ range n, i.choose k = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem newton {d : ℕ} {f : ℕ → A} (hf : Degree d f) (n : ℕ) :
    f n = ∑ i ∈ range (d+1), n.choose i • coeff f i := by
  induction d generalizing f n with
  | zero =>
    have h : ∀ i, diff f i = 0 := fun i => sub_eq_zero.mpr (hf i)
    simpa [h, coeff] using telescope f n
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right, one_smul, coeff]
    have h : ∀ j, diff f j =
        ∑ i ∈ range (d+1), j.choose i • coeff (diff f) i :=
      fun j => ih (f := diff f) hf j
    rw [telescope f n]
    simp_rw [h]
    rw [sum_comm, add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_smul, hockey]

theorem sum_newton {d : ℕ} {f : ℕ → A} (hf : Degree d f) (n : ℕ) :
    ∑ j ∈ range n, f j = ∑ i ∈ range (d+1), n.choose (i+1) • coeff f i := by
  calc
    _ = ∑ j ∈ range n, ∑ i ∈ range (d+1), j.choose i • coeff f i :=
      sum_congr rfl (fun j _ => newton hf j)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← Finset.sum_smul, hockey]

theorem dvd_kills {p n : ℕ} {x : A} (hp : p • x = 0) (h : p ∣ n) : n • x = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_comm, mul_smul, hp, smul_zero]

theorem choose_kills {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hi' : i < p)
    {x : A} (hx : p • x = 0) : p.choose i • x = 0 := by
  apply dvd_kills hx
  apply hp.dvd_choose_self <;> omega

theorem eval_prime {p d : ℕ} (hp : p.Prime) (hd : d < p)
    (hA : ∀ x : A, p • x = 0) {f : ℕ → A} (hf : Degree d f) : f p = f 0 := by
  rw [newton hf p, sum_range_succ']
  have h : ∑ i ∈ range d, p.choose (i+1) • coeff f (i+1) = 0 := by
    apply sum_eq_zero
    intro i hi
    have : i < d := mem_range.mp hi
    exact choose_kills hp (by omega) (by omega) (hA _)
  rw [h]
  simp [coeff]

end Differences

section Products

variable {R : Type*} [Ring R]

theorem degree_mul {m n : ℕ} {f g : ℕ → R} (hf : Degree m f) (hg : Degree n g) :
    Degree (m+n) (fun i => f i * g i) := by
  induction m generalizing f n g with
  | zero =>
    rw [Nat.zero_add]
    induction n generalizing g with
    | zero =>
      change ∀ i, f (i+1) * g (i+1) = f i * g i
      intro i
      rw [hf i, hg i]
    | succ n ih =>
      change Degree n (diff _)
      have e : diff (fun i => f i * g i) = fun i => f i * diff g i := by
        funext i
        dsimp [diff]
        rw [hf i, mul_sub]
      rw [e]
      exact ih (g := diff g) hg
  | succ m ih =>
    induction n generalizing g with
    | zero =>
      rw [Nat.add_zero]
      change Degree m (diff _)
      have e : diff (fun i => f i * g i) = fun i => diff f i * g i := by
        funext i
        dsimp [diff]
        rw [hg i, sub_mul]
      rw [e]
      exact ih (n := 0) (f := diff f) hf hg
    | succ n ih' =>
      change Degree (m.succ+n) (diff _)
      have e : diff (fun i => f i * g i) =
          fun i => diff f i * g (i+1) + f i * diff g i := by
        funext i
        dsimp [diff]
        rw [sub_mul, mul_sub]
        abel
      rw [e]
      apply degree_add
      · rw [Nat.succ_add]
        exact ih (f := diff f) hf (degree_shift hg)
      · exact ih' (g := diff g) hg

theorem degree_choose (b : ℕ) : Degree b (fun i => (i.choose b : R)) := by
  induction b with
  | zero =>
    change ∀ i : ℕ, ((i+1).choose 0 : R) = (i.choose 0 : R)
    simp
  | succ b ih =>
    change Degree b (diff _)
    have h : diff (fun i => (i.choose (b+1) : R)) = fun i => (i.choose b : R) := by
      funext i
      simp [diff, Nat.choose_succ_succ]
    rwa [h]

end Products

/-- Multiplicity of all entries using the same position. -/
def multiplicity : List ℕ → ℕ → ℕ
  | [], _ => 1
  | b :: bs, i => i.choose b * multiplicity bs i

/-- The outermost list starts with the largest selected position. -/
def ordered : List (List ℕ) → ℕ → ℕ
  | [], _ => 1
  | bs :: rest, n => ∑ i ∈ range n, ordered rest i * multiplicity bs i

def weight : List (List ℕ) → ℕ
  | [] => 0
  | bs :: rest => weight rest + bs.sum + 1

variable {R : Type*} [Ring R]

theorem degree_multiplicity (bs : List ℕ) :
    Degree bs.sum (fun i => (multiplicity bs i : R)) := by
  induction bs with
  | nil =>
    change ∀ i : ℕ, (multiplicity [] (i+1) : R) = (multiplicity [] i : R)
    intro i
    rfl
  | cons b bs ih =>
    simp only [List.sum_cons, multiplicity, Nat.cast_mul]
    exact degree_mul (degree_choose b) ih

theorem degree_ordered (cols : List (List ℕ)) :
    Degree (weight cols) (fun n => (ordered cols n : R)) := by
  induction cols with
  | nil =>
    change ∀ i : ℕ, (ordered [] (i+1) : R) = (ordered [] i : R)
    intro i
    rfl
  | cons bs rest ih =>
    simp only [weight, ordered, Nat.cast_sum, Nat.cast_mul]
    exact degree_sum (degree_mul ih (degree_multiplicity bs))

theorem weight_bound (cols : List (List ℕ)) (h : ∀ bs ∈ cols, bs ≠ []) :
    weight cols ≤ cols.flatten.length + cols.flatten.sum := by
  induction cols with
  | nil => simp [weight]
  | cons bs rest ih =>
    have ht : ∀ u ∈ rest, u ≠ [] := fun u hu => h u (by simp [hu])
    have hb : 0 < bs.length := List.length_pos_iff.mpr (h bs (by simp))
    specialize ih ht
    simp only [weight, List.flatten_cons, List.length_append, List.sum_append]
    omega

theorem ordered_dvd {p : ℕ} (hp : p.Prime) {cols : List (List ℕ)}
    (hne : cols ≠ []) (hd : weight cols < p) : p ∣ ordered cols p := by
  have hz : ∀ z : ZMod p, p • z = 0 := by
    intro z
    simp [nsmul_eq_mul]
  have e := eval_prime hp hd hz (degree_ordered (R := ZMod p) cols)
  rw [← ZMod.natCast_eq_zero_iff]
  rw [e]
  cases cols with
  | nil => exact (hne rfl).elim
  | cons bs rest => simp [ordered]

/-- Every surviving nonlinear bracket has a multiplicity divisible by p. -/
theorem nonlinear_dvd {p : ℕ} (hp : p.Prime) {cols : List (List ℕ)}
    (h : ∀ bs ∈ cols, bs ≠ []) (hn : 2 ≤ cols.flatten.length)
    (hw : 2 * cols.flatten.length + cols.flatten.sum ≤ p+1) :
    p ∣ ordered cols p := by
  have hne : cols ≠ [] := by
    intro he
    subst cols
    simp at hn
  have := weight_bound cols h
  exact ordered_dvd hp hne (by omega)

theorem nonlinear_zero {p : ℕ} (hp : p.Prime) {cols : List (List ℕ)}
    (h : ∀ bs ∈ cols, bs ≠ []) (hn : 2 ≤ cols.flatten.length)
    (hw : 2 * cols.flatten.length + cols.flatten.sum ≤ p+1)
    {A : Type*} [AddCommGroup A] {z : A} (hz : p • z = 0) :
    ordered cols p • z = 0 :=
  dvd_kills hz (nonlinear_dvd hp h hn hw)

end Kourovka1490.Power

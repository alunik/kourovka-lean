import K345.Basic
import K345.Paths

namespace K345
open Matrix
open scoped commutatorElement

variable {n : ℕ}

private lemma off_diag {x : MU n} {i j : Fin n} (h : i < j) :
    (x.val - 1) i j = x.val i j := by
  rw [Matrix.sub_apply, Matrix.one_apply_ne h.ne, sub_zero]

/-- On or below the first possible nonzero superdiagonal, products of two
strictly upper increments give no contribution to a power. -/
private lemma leading_power {x : MU n} {m : ℕ} (hm : 0 < m)
    (hz : ∀ a b : Fin n, b.val < a.val + m → (x.val - 1) a b = 0)
    (k : ℕ) (i j : Fin n) (hij : j.val ≤ i.val + m) :
    ((x ^ k).val - 1) i j = (k : ℤ) * (x.val - 1) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    have hprod : (((x ^ k).val - 1) * (x.val - 1)) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases h : j.val < t.val + m
      · rw [hz t j h, mul_zero]
      · rw [ih i t (by omega), hz i t (by omega), mul_zero, zero_mul]
    have heq : (x ^ (k+1)).val - 1 = ((x ^ k).val - 1) + (x.val - 1) +
        ((x ^ k).val - 1) * (x.val - 1) := by
      rw [pow_succ, Units.val_mul]
      noncomm_ring
    rw [heq, Matrix.add_apply, hprod, add_zero, Matrix.add_apply, ih i j hij,
        Nat.cast_succ, add_mul, one_mul]

private lemma first_nonzero {x : MU n} (hx : Upper x) (hne : x ≠ 1) :
    ∃ i j : Fin n, i < j ∧ x.val i j ≠ 0 ∧
      ∀ a b : Fin n, b.val < a.val + (j.val - i.val) → (x.val - 1) a b = 0 := by
  classical
  have hex : ∃ m : ℕ, ∃ i j : Fin n,
      j.val - i.val = m ∧ (x.val - 1) i j ≠ 0 := by
    by_contra h
    apply hne
    apply Units.ext
    change x.val = (1 : Mat n)
    apply sub_eq_zero.mp
    ext i j
    by_contra hne'
    exact h ⟨_, i, j, rfl, hne'⟩
  obtain ⟨i, j, hmin, hne'⟩ := Nat.find_spec hex
  have hij : i < j := lt_of_not_ge (fun h => hne' (hx i j h))
  rw [off_diag hij] at hne'
  refine ⟨i, j, hij, hne', ?_⟩
  intro a b hab
  by_contra hn
  exact Nat.find_min hex (m := b.val - a.val) (by omega) ⟨a, b, rfl, hn⟩

/-- Positive powers preserve the first nonzero superdiagonal. -/
theorem ut_torsionFree {x : MU n} (hx : Upper x) {k : ℕ} (hk : 0 < k)
    (hp : x ^ k = 1) : x = 1 := by
  by_contra hne
  obtain ⟨i,j,hij,hn,hz⟩ := first_nonzero hx hne
  have h := leading_power (by omega) hz k i j (by omega)
  rw [hp, Units.val_one, sub_self, Matrix.zero_apply, off_diag hij] at h
  exact mul_ne_zero (Int.natCast_pos.mpr hk).ne' hn h.symm

/-- An odd entry on the leading superdiagonal excludes a unitriangular square. -/
theorem leading_not_sq {x y : MU n} (hx : LeadingOdd x) (hy : Upper y) : y^2 ≠ x := by
  rintro rfl
  obtain ⟨i,j,hij,hodd,hzero⟩ := hx
  by_cases hone : y = 1
  · apply hodd
    rw [hone, one_pow, Units.val_one, Matrix.one_apply_ne hij.ne]
    exact dvd_zero _
  obtain ⟨a,b,hab,hn,hz⟩ := first_nonzero hy hone
  have hle : j.val ≤ i.val + (b.val - a.val) := by
    by_contra h
    have hp := leading_power (by omega) hz 2 a b (by omega)
    rw [off_diag hab, off_diag hab, hzero a b hab (by omega)] at hp
    exact mul_ne_zero (by norm_num : ((2 : ℕ) : ℤ) ≠ 0) hn hp.symm
  apply hodd
  have hp := leading_power (by omega) hz 2 i j hle
  rw [off_diag hij, off_diag hij] at hp
  exact ⟨y.val i j, by simpa using hp⟩

private lemma odd_product {a b : ℤ} (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    ¬ (2 : ℤ) ∣ a*b :=
  fun h => (Int.prime_two.dvd_mul.mp h).elim ha hb

private lemma chain_incl {d : ℕ} {P Q : Subgroup (MU n)} (h : Chain d P Q) : P ≤ Q := by
  induction h with
  | zero => exact le_rfl
  | step _ h _ ih => exact h.trans ih

private lemma odd_witness {P : Subgroup (MU n)} {a b : Fin n} {A : ℤ}
    (hab : a < b) (ha : ¬ (2 : ℤ) ∣ A) (hT : HasT P a b A) :
    ∃ z ∈ P, LeadingOdd z := by
  obtain ⟨z,hz,hval⟩ := hT
  refine ⟨z,hz,a,b,hab,?_,?_⟩
  · rw [hval, Matrix.add_apply, Matrix.one_apply_ne hab.ne, zero_add, Matrix.single_apply_same]
    exact ha
  · intro i j hij hlt
    have hne : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; omega
    rw [hval, Matrix.add_apply, Matrix.one_apply_ne hij.ne, Matrix.single_apply,
        ite_eq_right hne, add_zero]

/-- For a sufficiently long interval we can prescribe its endpoints.  The
coefficient works simultaneously for all extensions on the left, as required
when the next sandwich multiplies a whole column of transvections. -/
private lemma odd_block (d L : ℕ) (hL : 0 < L) :
    ∃ w : ℕ, 0 < w ∧ ∀ {n : ℕ} {P : Subgroup (MU n)} {x : MU n},
      Chain d P (ut n) → x ∈ P → Spread x L →
      ∀ a b : Fin n, a.val + w ≤ b.val →
        ∃ A : ℤ, ¬ (2 : ℤ) ∣ A ∧ ∀ t, t ≤ a → HasT P t b A := by
  induction d with
  | zero =>
    refine ⟨L, hL, ?_⟩
    intro n P x hc _ _ a b hab
    cases hc
    refine ⟨1, by norm_num, ?_⟩
    intro t ht
    exact ut_T (by omega) 1
  | succ d ih =>
    obtain ⟨w,hw,ih⟩ := ih
    refine ⟨w + L + w, by omega, ?_⟩
    intro n P x hc hx hspread a b hab
    have hu : Upper x := ut_upper (chain_incl hc hx)
    cases hc with
    | step hv hPV hn =>
      let u : Fin n := ⟨a.val + w, by omega⟩
      let v : Fin n := ⟨a.val + w + L, by omega⟩
      obtain ⟨i,j,hui,hij,hjv,hodd⟩ := hspread u v le_rfl
      change a.val + w ≤ i.val at hui
      change j.val ≤ a.val + w + L at hjv
      obtain ⟨A,ha,hA⟩ := ih hv (hPV hx) hspread a i hui
      obtain ⟨B,hb,hB⟩ := ih hv (hPV hx) hspread j b (by omega)
      refine ⟨A * x.val i j * B, odd_product (odd_product ha hodd) hb, ?_⟩
      intro t ht
      exact sandwich hPV hn hx hu (by omega) hij (by omega)
        (fun r hr => hA r (hr.trans ht)) (hB j le_rfl)

/-- Concatenate odd transvections across a common index.  The zeroth
mathlib lower central term is the subgroup itself. -/
private lemma odd_series (d r L : ℕ) (hL : 0 < L) :
    ∃ w : ℕ, 0 < w ∧ ∀ {n : ℕ} {P : Subgroup (MU n)} {x : MU n},
      Chain d P (ut n) → x ∈ P → Spread x L →
      ∀ a b : Fin n, a.val + w ≤ b.val →
        ∃ A : ℤ, ¬ (2 : ℤ) ∣ A ∧ HasT (P.lowerCentralSeries r) a b A := by
  obtain ⟨w,hw,hblock⟩ := odd_block d L hL
  induction r with
  | zero =>
    refine ⟨w, hw, ?_⟩
    intro n P x hc hx hspread a b hab
    obtain ⟨A,ha,hA⟩ := hblock hc hx hspread a b hab
    exact ⟨A,ha,hA a le_rfl⟩
  | succ r ih =>
    obtain ⟨v,hv,ih⟩ := ih
    refine ⟨v + w, by omega, ?_⟩
    intro n P x hc hx hspread a b hab
    let t : Fin n := ⟨a.val + v, by omega⟩
    have ht : t.val = a.val + v := rfl
    obtain ⟨A,ha,hA⟩ := ih hc hx hspread a t ht.ge
    obtain ⟨B,hb,hB⟩ := hblock hc hx hspread t b (by omega)
    exact ⟨A * B, odd_product ha hb, hA.mul_comm (hB t le_rfl) (by omega) (by omega)⟩

/-- The bound depends only on the defect, lower central term, and maximum
length of an interval without an odd entry. -/
theorem finite_odd (d r L : ℕ) (hL : 0 < L) :
    ∃ M : ℕ, ∀ (n : ℕ) (P : Subgroup (MU n)) (x : MU n), M ≤ n →
      Chain d P (ut n) → x ∈ P → Spread x L →
        ∃ z ∈ P.lowerCentralSeries r, LeadingOdd z := by
  obtain ⟨w,hw,h⟩ := odd_series d r L hL
  refine ⟨w + 1, ?_⟩
  intro n P x hn hc hx hspread
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨w, by omega⟩
  obtain ⟨A,ha,hA⟩ := h hc hx hspread a b (by change 0 + w ≤ w; omega)
  exact odd_witness (show a < b from hw) ha hA

end K345

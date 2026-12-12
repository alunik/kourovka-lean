import Mathlib

/-!
# Signed windows, recurrence and rare marks

Use doubled coordinates on the half-integer grid. A site x has letter a or b according
to its parity, and a Boolean sign. Translations preserving the alphabet have even
displacement. A reversal reads backwards and complements signs. All radii, site
distances and gap bounds below are in half-units.

The explicit example uses the least significant nonzero ternary digit of 2x+1.
The separation and coarsening theorems work for *every* quasi-periodic labelling.
-/

namespace K2179.Recurrence

abbrev Labels := ℤ → Bool

/-- Each half-open interval of length B contains an occurrence. -/
def Syndetic (P : ℤ → Prop) : Prop :=
  ∃ B : ℤ, 0 < B ∧ ∀ a : ℤ, ∃ b : ℤ, a ≤ b ∧ b < a + B ∧ P b

/-- Equality of the full labelled windows, including the letter types. -/
def Straight (ρ : Labels) (r : ℕ) (x y : ℤ) : Prop :=
  x % 2 = y % 2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (x + i) = ρ (y + i)

/-- Comparison after reading backwards and changing all signs. -/
def Reversed (ρ : Labels) (r : ℕ) (x y : ℤ) : Prop :=
  x % 2 = y % 2 ∧ ∀ i : ℤ, i.natAbs ≤ r → ρ (x + i) = !(ρ (y - i))

def Same (ρ : Labels) (r : ℕ) (x y : ℤ) : Prop :=
  Straight ρ r x y ∨ Reversed ρ r x y

/-- Both orientations of every finite window occur with bounded gaps. -/
structure QuasiPeriodic (ρ : Labels) : Prop where
  copies : ∀ (r : ℕ) (x : ℤ), Syndetic (Straight ρ r x)
  mirrors : ∀ (r : ℕ) (x : ℤ), Syndetic (Reversed ρ r x)

/-- A local, reversal-invariant test on sites. -/
def Recognizes (ρ : Labels) (r : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ x y : ℤ, Same ρ r x y → (P x ↔ P y)

variable {ρ : Labels} {r s : ℕ} {x y z : ℤ} {P Q : ℤ → Prop}

theorem Syndetic.mono (h : Syndetic P) (hp : ∀ t, P t → Q t) : Syndetic Q := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun a => ?_⟩
  obtain ⟨b, ha, hb, hpb⟩ := h a
  exact ⟨b, ha, hb, hp b hpb⟩

theorem Syndetic.exists_site (h : Syndetic P) : ∃ t, P t := by
  obtain ⟨_, _, hs⟩ := h
  obtain ⟨t, _, _, ht⟩ := hs 0
  exact ⟨t, ht⟩

theorem syndetic_of_progression (a d : ℤ) (hd : 0 < d)
    (h : ∀ k : ℤ, P (a + d * k)) : Syndetic P := by
  refine ⟨d, hd, fun t => ?_⟩
  have hn := Int.emod_nonneg (a - t) (ne_of_gt hd)
  have hl := Int.emod_lt_of_pos (a - t) hd
  refine ⟨t + (a - t) % d, by omega, by omega, ?_⟩
  have he : t + (a - t) % d = a + d * (-((a - t) / d)) := by
    rw [mul_neg]
    have := Int.emod_add_mul_ediv (a - t) d
    omega
  rw [he]
  exact h _

section Example

/-- Strip factors of three and distinguish residues one and two. The value at zero
is immaterial because the actual arguments of this function are all odd. -/
def digit (t : ℤ) : Bool :=
  if _h : t = 0 then false
  else if _k : t % 3 = 0 then digit (t / 3)
  else decide (t % 3 = 1)
termination_by t.natAbs
decreasing_by omega

private theorem digit_three (t : ℤ) : digit (3 * t) = digit t := by
  by_cases ht : t = 0
  · rw [ht, mul_zero]
  have hne : 3 * t ≠ 0 := by omega
  have hm : (3 * t) % 3 = 0 := by omega
  have hd : (3 * t) / 3 = t := by omega
  conv_lhs => rw [digit]
  simp [hne, hm, hd]

private theorem digit_one {t : ℤ} (ht : t % 3 = 1) : digit t = true := by
  have hne : t ≠ 0 := by omega
  rw [digit]
  simp [hne, ht]

private theorem digit_two {t : ℤ} (ht : t % 3 = 2) : digit t = false := by
  have hne : t ≠ 0 := by omega
  rw [digit]
  simp [hne, ht]

/-- The same positive odd step works for every nonzero argument of bounded size,
with sign complementation on the reflected progressions. -/
theorem digit_period (n : ℕ) :
    ∃ p : ℤ, 0 < p ∧ p % 2 = 1 ∧
      ∀ t : ℤ, t ≠ 0 → t.natAbs ≤ n → ∀ k : ℤ,
        digit (t + p * k) = digit t ∧ digit (-t + p * k) = !(digit t) := by
  induction n with
  | zero =>
    refine ⟨1, by omega, by omega, ?_⟩
    intro t ht hn
    omega
  | succ n ih =>
    obtain ⟨p, hp, hpodd, hs⟩ := ih
    refine ⟨3 * p, by omega, by omega, ?_⟩
    intro t ht hn k
    rw [mul_assoc (3 : ℤ) p k]
    have hc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hc with h | h | h
    · have he : t = 3 * (t / 3) := by omega
      have ha : t + 3 * (p * k) = 3 * (t / 3 + p * k) := by omega
      have hb : -t + 3 * (p * k) = 3 * (-(t / 3) + p * k) := by omega
      have ht' : digit t = digit (t / 3) :=
        (congrArg digit he).trans (digit_three _)
      rw [ha, hb, digit_three, digit_three, ht']
      exact hs (t / 3) (by omega) (by omega) k
    · have ha : (t + 3 * (p * k)) % 3 = 1 := by omega
      have hb : (-t + 3 * (p * k)) % 3 = 2 := by omega
      rw [digit_one ha, digit_two hb, digit_one h]
      exact ⟨rfl, rfl⟩
    · have ha : (t + 3 * (p * k)) % 3 = 2 := by omega
      have hb : (-t + 3 * (p * k)) % 3 = 1 := by omega
      rw [digit_two ha, digit_one hb, digit_two h]
      exact ⟨rfl, rfl⟩

/-- An explicit signed labelling of the doubled grid. -/
def ternary : Labels := fun x => digit (2 * x + 1)

/-- An odd local period p gives parity-preserving copies at x + 2pk and
parity-preserving reversed copies at -x - 1 + p + 2pk. -/
theorem ternary_quasiPeriodic : QuasiPeriodic ternary := by
  constructor
  · intro r x
    obtain ⟨p, hp, _, hs⟩ := digit_period (2 * x.natAbs + 2 * r + 1)
    apply syndetic_of_progression x (2 * p) (by omega)
    intro k
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (2 : ℤ) p k]
      omega
    intro i hi
    change digit (2 * (x + i) + 1) = digit (2 * (x + 2 * p * k + i) + 1)
    rw [show 2 * (x + 2 * p * k + i) + 1 =
        2 * (x + i) + 1 + p * (4 * k) by ring]
    exact (hs (2 * (x + i) + 1) (by omega) (by omega) (4 * k)).1.symm
  · intro r x
    obtain ⟨p, hp, hodd, hs⟩ := digit_period (2 * x.natAbs + 2 * r + 1)
    apply syndetic_of_progression (-x - 1 + p) (2 * p) (by omega)
    intro k
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (2 : ℤ) p k]
      omega
    intro i hi
    change digit (2 * (x + i) + 1) = !(digit (2 * (-x - 1 + p + 2 * p * k - i) + 1))
    rw [show 2 * (-x - 1 + p + 2 * p * k - i) + 1 =
        -(2 * (x + i) + 1) + p * (2 + 4 * k) by ring]
    rw [(hs (2 * (x + i) + 1) (by omega) (by omega) (2 + 4 * k)).2, Bool.not_not]

theorem exists_quasiPeriodic : ∃ ρ : Labels, QuasiPeriodic ρ :=
  ⟨ternary, ternary_quasiPeriodic⟩

end Example

section Comparisons

theorem Same.parity (h : Same ρ r x y) : x % 2 = y % 2 :=
  h.elim (fun he => he.1) (fun he => he.1)

theorem Same.refl (ρ : Labels) (r : ℕ) (x : ℤ) : Same ρ r x x :=
  Or.inl ⟨rfl, fun _ _ => rfl⟩

theorem Same.shrink (h : Same ρ r x y) (hs : s ≤ r) : Same ρ s x y := by
  rcases h with h | h
  · exact Or.inl ⟨h.1, fun i hi => h.2 i (hi.trans hs)⟩
  · exact Or.inr ⟨h.1, fun i hi => h.2 i (hi.trans hs)⟩

theorem Same.symm (h : Same ρ r x y) : Same ρ r y x := by
  rcases h with h | h
  · exact Or.inl ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩
  · refine Or.inr ⟨h.1.symm, ?_⟩
    intro i hi
    have he := h.2 (-i) (by omega)
    rw [show x + -i = x - i by omega, show y - -i = y + i by omega] at he
    rw [he, Bool.not_not]

theorem Same.trans (h : Same ρ r x y) (k : Same ρ r y z) : Same ρ r x z := by
  have hp := h.parity.trans k.parity
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl ⟨hp, fun i hi => (h.2 i hi).trans (k.2 i hi)⟩
  · exact Or.inr ⟨hp, fun i hi => (h.2 i hi).trans (k.2 i hi)⟩
  · refine Or.inr ⟨hp, ?_⟩
    intro i hi
    have he := k.2 (-i) (by omega)
    rw [show y + -i = y - i by omega, show z + -i = z - i by omega] at he
    rw [h.2 i hi, he]
  · refine Or.inl ⟨hp, ?_⟩
    intro i hi
    have he := k.2 (-i) (by omega)
    rw [show y + -i = y - i by omega, show z - -i = z + i by omega] at he
    rw [h.2 i hi, he, Bool.not_not]

theorem recognizes_window (ρ : Labels) (r : ℕ) (x : ℤ) :
    Recognizes ρ r (Same ρ r x) :=
  fun _ _ h => ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩

private theorem sign_ne_complement (b : Bool) : b ≠ !b := by
  cases b <;> simp

/-- A reversed comparison fails once the two windows contain their midpoint. -/
theorem no_near_reversal (hd : (y - x).natAbs ≤ r) : ¬ Reversed ρ r x y := by
  rintro ⟨hp, hw⟩
  let i : ℤ := (y - x) / 2
  have hi : i.natAbs ≤ r := by dsimp [i]; omega
  have he : x + i = y - i := by dsimp [i]; omega
  have h := hw i hi
  rw [he] at h
  exact sign_ne_complement _ h

/-- Direct and reversed copies of the same pattern have opposite centre signs. -/
theorem Reversed.center (h : Reversed ρ r x y) : ρ x = !(ρ y) := by
  simpa using h.2 0 (by simp)

theorem Straight.center (h : Straight ρ r x y) : ρ x = ρ y := by
  simpa using h.2 0 (by simp)

end Comparisons

section UniformSeparation

/-- If d were a period, a reversed window about 0 would give a contradiction at
the midpoint reduced modulo d. The actual midpoint can be arbitrarily far away. -/
theorem QuasiPeriodic.no_period (hρ : QuasiPeriodic ρ) {d : ℤ} (hd : d ≠ 0) :
    ¬ Function.Periodic ρ d := by
  intro hp
  obtain ⟨c, hc⟩ := (hρ.mirrors d.natAbs 0).exists_site
  let i := (c / 2) % d
  have hn : 0 ≤ i := Int.emod_nonneg _ hd
  have hl : i < (d.natAbs : ℤ) := by
    rw [← Int.abs_eq_natAbs]
    exact Int.emod_lt_abs _ hd
  have hm := hc.2 i (by omega)
  have hc2 : 0 % 2 = c % 2 := hc.1
  have he : i + d * (c / 2 / d) = c / 2 := Int.emod_add_mul_ediv _ _
  have hi : c - i = i + 2 * (c / 2 / d) * d := by
    calc
      c - i = 2 * (i + d * (c / 2 / d)) - i := by omega
      _ = i + 2 * (c / 2 / d) * d := by ring
  have hper : ρ (i + 2 * (c / 2 / d) * d) = ρ i := by
    simpa using hp.int_mul (2 * (c / 2 / d)) i
  rw [zero_add, hi, hper] at hm
  exact sign_ne_complement _ hm

/-- Mismatches for a fixed nonzero shift recur with bounded gaps. -/
theorem QuasiPeriodic.mismatches (hρ : QuasiPeriodic ρ) {d : ℤ} (hd : d ≠ 0) :
    Syndetic (fun t => ρ t ≠ ρ (t + d)) := by
  have hw : ∃ x : ℤ, ρ x ≠ ρ (x + d) := by
    by_contra! h
    exact hρ.no_period hd (fun t => (h t).symm)
  obtain ⟨t, ht⟩ := hw
  refine (hρ.copies d.natAbs t).mono ?_
  intro y hy
  have h0 := hy.center
  have h1 := hy.2 d le_rfl
  exact fun e => ht (h0.trans (e.trans h1.symm))

/-- One radius works simultaneously at all sites and for both orientations.
This is stronger than isolating the occurrences of one prescribed window. -/
theorem QuasiPeriodic.uniform_separation (hρ : QuasiPeriodic ρ) (L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧
      ∀ x y : ℤ, x < y → y ≤ x + L → ¬ Same ρ r x y := by
  induction L with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro x y hxy hy
    omega
  | succ L ih =>
    obtain ⟨r, _, hr⟩ := ih
    obtain ⟨B, hB, hdiff⟩ :=
      hρ.mismatches (d := (L : ℤ) + 1) (by omega)
    let R := r + (L + 1) + B.toNat
    have hR : L + 1 ≤ R := by dsimp [R]; omega
    have hB' : B ≤ (R : ℤ) := by dsimp [R]; omega
    have hr' : r ≤ R := by dsimp [R]; omega
    refine ⟨R, hR, ?_⟩
    intro x y hxy hy he
    by_cases hsmall : y ≤ x + L
    · exact hr x y hxy hsmall (he.shrink hr')
    rcases he with he | he
    · obtain ⟨t, ht, ht', hne⟩ := hdiff x
      have hm := he.2 (t - x) (by omega)
      rw [show x + (t - x) = t by omega,
          show y + (t - x) = t + ((L : ℤ) + 1) by omega] at hm
      exact hne hm
    · exact no_near_reversal (by omega) he

theorem QuasiPeriodic.finite_separation (hρ : QuasiPeriodic ρ) (S : Finset ℤ) :
    ∃ r : ℕ, ∀ x ∈ S, ∀ y ∈ S, Same ρ r x y → x = y := by
  let K := S.sup Int.natAbs
  obtain ⟨r, _, hr⟩ := hρ.uniform_separation (K + K)
  refine ⟨r, ?_⟩
  intro x hx y hy he
  have hx' : x.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hx
  have hy' : y.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hy
  rcases lt_trichotomy x y with h | h | h
  · exact (hr x y h (by omega) he).elim
  · exact h
  · exact (hr y x h (by omega) he.symm).elim

end UniformSeparation

section Cuts

/-- Two successive members of the cut set. -/
def Next (P : ℤ → Prop) (x y : ℤ) : Prop :=
  P x ∧ P y ∧ x < y ∧ ∀ t : ℤ, x < t → t < y → ¬ P t

theorem Syndetic.has_next (h : Syndetic P) (hx : P x) : ∃ y, Next P x y := by
  classical
  obtain ⟨_, _, hs⟩ := h
  obtain ⟨y, hy, _, hpy⟩ := hs (x + 1)
  let S := (Finset.Ioc x y).filter P
  have hS : S.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hpy⟩⟩
  have hm : S.min' hS ∈ Finset.Ioc x y ∧ P (S.min' hS) :=
    Finset.mem_filter.mp (S.min'_mem hS)
  have hi := Finset.mem_Ioc.mp hm.1
  refine ⟨S.min' hS, hx, hm.2, hi.1, ?_⟩
  intro t h1 h2 ht
  have ht' : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2.le.trans hi.2⟩, ht⟩
  exact (not_lt_of_ge (S.min'_le t ht')) h2

theorem Syndetic.has_prev (h : Syndetic P) (hx : P x) : ∃ y, Next P y x := by
  classical
  obtain ⟨B, _, hs⟩ := h
  obtain ⟨y, _, hy, hpy⟩ := hs (x - B)
  let S := (Finset.Ico y x).filter P
  have hS : S.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hpy⟩⟩
  have hm : S.max' hS ∈ Finset.Ico y x ∧ P (S.max' hS) :=
    Finset.mem_filter.mp (S.max'_mem hS)
  have hi := Finset.mem_Ico.mp hm.1
  refine ⟨S.max' hS, hm.2, hx, hi.2, ?_⟩
  intro t h1 h2 ht
  have ht' : t ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi.1.trans h1.le, h2⟩, ht⟩
  exact (not_lt_of_ge (S.le_max' t ht')) h1

theorem Syndetic.bounded_gaps (h : Syndetic P) :
    ∃ B : ℤ, 0 < B ∧ ∀ x y, Next P x y → y ≤ x + B := by
  obtain ⟨B, hB, hs⟩ := h
  refine ⟨B, hB, ?_⟩
  intro x y hn
  obtain ⟨t, ht, ht', hpt⟩ := hs (x + 1)
  by_contra! h
  exact hn.2.2.2 t (by omega) (by omega) hpt

/-- Cuts are on the original integer grid, hence on the even doubled sites. -/
structure Cuts (ρ : Labels) (P : ℤ → Prop) (r : ℕ) : Prop where
  even : ∀ x, P x → x % 2 = 0
  rule : Recognizes ρ r P
  frequent : Syndetic P

theorem initial_cuts (ρ : Labels) : Cuts ρ (fun t => t % 2 = 0) 0 := by
  refine ⟨fun _ h => h, ?_, ?_⟩
  · intro x y he
    exact ⟨fun hx => he.parity.symm.trans hx, fun hy => he.parity.trans hy⟩
  · apply syndetic_of_progression 0 2 (by omega)
    intro k
    omega

/-- Both oriented occurrences of any chosen cut pattern are syndetic in the cut
set. The sign refers to the centre of the pattern, in physical coordinates. -/
theorem Cuts.both_signs (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (hx : P x) :
    Syndetic (fun y => P y ∧ ρ y = ρ x) ∧ Syndetic (fun y => P y ∧ ρ y = !(ρ x)) := by
  constructor
  · refine (hρ.copies r x).mono ?_
    intro y hy
    exact ⟨(h.rule x y (Or.inl hy)).mp hx, hy.center.symm⟩
  · refine (hρ.mirrors r x).mono ?_
    intro y hy
    exact ⟨(h.rule x y (Or.inr hy)).mp hx, by rw [hy.center, Bool.not_not]⟩

/-- Mark exactly the direct and reversed occurrences of the window at an old cut.
The new cut rule has finite radius, all gaps exceed L, and a finite upper bound
also exists. The lower bound holds even for nonconsecutive distinct marks. -/
theorem Cuts.rare_marks (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (hx : P x) (L : ℕ) :
    ∃ s : ℕ, r ≤ s ∧ Cuts ρ (Same ρ s x) s ∧
      Same ρ s x x ∧
      (∀ y, Same ρ s x y → P y) ∧
      (∀ y z, Same ρ s x y → Same ρ s x z → y < z → y + L < z) ∧
      ∃ B : ℤ, 0 < B ∧ ∀ y z, Next (Same ρ s x) y z → z ≤ y + B := by
  obtain ⟨u, _, hu⟩ := hρ.uniform_separation L
  let s := max r u
  have hr : r ≤ s := le_max_left _ _
  have hu' : u ≤ s := le_max_right _ _
  have inherits : ∀ y, Same ρ s x y → P y :=
    fun y he => (h.rule x y (he.shrink hr)).mp hx
  have hs : Syndetic (Same ρ s x) :=
    (hρ.copies s x).mono (fun _ he => Or.inl he)
  have hc : Cuts ρ (Same ρ s x) s :=
    ⟨fun y hy => h.even y (inherits y hy), recognizes_window ρ s x, hs⟩
  refine ⟨s, hr, hc, Same.refl ρ s x, inherits, ?_, hs.bounded_gaps⟩
  intro y z hy hz hyz
  by_contra! hle
  exact hu y z hyz hle ((hy.symm.trans hz).shrink hu')

/-- Coarsening is available at every stage. The marked point can be chosen from
the old cut set, which is nonempty by recurrence. -/
theorem Cuts.coarsen (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (L : ℕ) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ρ Q s ∧ (∀ y, Q y → P y) ∧
      ∃ B : ℤ, 0 < B ∧ ∀ y z, Next Q y z → y + L < z ∧ z ≤ y + B := by
  obtain ⟨x, hx⟩ := h.frequent.exists_site
  obtain ⟨s, _, hc, _, sub, sep, B, hb, bound⟩ := h.rare_marks hρ hx L
  refine ⟨Same ρ s x, s, hc, sub, B, hb, ?_⟩
  intro y z hyz
  exact ⟨sep y z hyz.1 hyz.2.1 hyz.2.2.1, bound y z hyz⟩

end Cuts

section LocalTypes

/-- An actual finite alphabet for tile types, recording parity and a bounded
window up to signed reversal. -/
abbrev Offset (r : ℕ) := ↥(Finset.Icc (-(r : ℤ)) (r : ℤ))
abbrev Window (r : ℕ) := Fin 2 × (Offset r → Bool)

def frontWord (ρ : Labels) (r : ℕ) (x : ℤ) : Window r :=
  (⟨(x % 2).toNat, by omega⟩, fun i => ρ (x + i.val))

def backWord (ρ : Labels) (r : ℕ) (x : ℤ) : Window r :=
  (⟨(x % 2).toNat, by omega⟩, fun i => !(ρ (x - i.val)))

def tag (ρ : Labels) (r : ℕ) (x : ℤ) : Set (Window r) :=
  {frontWord ρ r x, backWord ρ r x}

theorem finite_tags (r : ℕ) : Finite (Set (Window r)) := by
  classical
  infer_instance

private theorem offset_le (i : Offset r) : i.val.natAbs ≤ r := by
  have h := Finset.mem_Icc.mp i.property
  omega

theorem straight_iff_frontWord : Straight ρ r x y ↔ frontWord ρ r x = frontWord ρ r y := by
  constructor
  · intro h
    refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
    funext i
    exact h.2 i.val (offset_le i)
  · intro h
    have hp : (x % 2).toNat = (y % 2).toNat :=
      congrArg (fun w : Window r => w.1.val) h
    refine ⟨by omega, ?_⟩
    intro i hi
    let t : Offset r := ⟨i, Finset.mem_Icc.mpr (by omega)⟩
    exact congrArg (fun w : Window r => w.2 t) h

theorem reversed_iff_backWord : Reversed ρ r x y ↔ frontWord ρ r x = backWord ρ r y := by
  constructor
  · intro h
    refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
    funext i
    exact h.2 i.val (offset_le i)
  · intro h
    have hp : (x % 2).toNat = (y % 2).toNat :=
      congrArg (fun w : Window r => w.1.val) h
    refine ⟨by omega, ?_⟩
    intro i hi
    let t : Offset r := ⟨i, Finset.mem_Icc.mpr (by omega)⟩
    exact congrArg (fun w : Window r => w.2 t) h

theorem tag_eq_iff : tag ρ r x = tag ρ r y ↔ Same ρ r x y := by
  constructor
  · intro h
    have hx : frontWord ρ r x ∈ tag ρ r x := by simp [tag]
    rw [h] at hx
    simpa only [tag, Set.mem_insert_iff, Set.mem_singleton_iff, Same,
      straight_iff_frontWord, reversed_iff_backWord] using hx
  · intro h
    unfold tag
    rcases h with h | h
    · have hb : backWord ρ r x = backWord ρ r y := by
        refine Prod.ext (Fin.ext (congrArg Int.toNat h.1)) ?_
        funext i
        have hi := offset_le i
        have he := h.2 (-i.val) (by omega)
        rw [show x + -i.val = x - i.val by omega,
            show y + -i.val = y - i.val by omega] at he
        exact congrArg Bool.not he
      rw [straight_iff_frontWord.mp h, hb]
    · have hs : Reversed ρ r y x := by
        refine ⟨h.1.symm, ?_⟩
        intro i hi
        have he := h.2 (-i) (by omega)
        rw [show x + -i = x - i by omega, show y - -i = y + i by omega] at he
        rw [he, Bool.not_not]
      rw [reversed_iff_backWord.mp h, ← reversed_iff_backWord.mp hs]
      exact Set.pair_comm _ _

/-- Refine a pre-existing type radius r. The new labels have a finite alphabet,
distinguish all sites at bounded nonzero distance, and determine the old labels. -/
theorem QuasiPeriodic.separated_types (hρ : QuasiPeriodic ρ) (r L : ℕ) :
    ∃ s : ℕ, r ≤ s ∧ Finite (Set (Window s)) ∧
      (∀ x y, tag ρ s x = tag ρ s y → tag ρ r x = tag ρ r y) ∧
      (∀ x y, tag ρ s x = tag ρ s y → x < y → x + L < y) := by
  obtain ⟨u, _, hu⟩ := hρ.uniform_separation L
  let s := max r u
  refine ⟨s, le_max_left _ _, finite_tags s, ?_, ?_⟩
  · intro x y he
    exact tag_eq_iff.mpr ((tag_eq_iff.mp he).shrink (le_max_left _ _))
  · intro x y he hxy
    by_contra! hle
    exact hu x y hxy hle ((tag_eq_iff.mp he).shrink (le_max_right _ _))

end LocalTypes

section Midpoints

/-- A midpoint in doubled coordinates, with half-length d counted in the same units. -/
def Midpoint (P : ℤ → Prop) (m : ℤ) : Prop :=
  ∃ d : ℤ, Next P (m - d) (m + d)

theorem Cuts.exists_midpoint (h : Cuts ρ P r) : ∃ m, Midpoint P m := by
  obtain ⟨a, ha⟩ := h.frequent.exists_site
  obtain ⟨b, hab⟩ := h.frequent.has_next ha
  have he := h.even a ha
  have hf := h.even b hab.2.1
  refine ⟨(a + b) / 2, (b - a) / 2, ?_⟩
  rw [show (a + b) / 2 - (b - a) / 2 = a by omega,
      show (a + b) / 2 + (b - a) / 2 = b by omega]
  exact hab

theorem Syndetic.radius_bound (h : Syndetic P) :
    ∃ k : ℕ, ∀ m d : ℤ, Next P (m - d) (m + d) → d.natAbs ≤ k := by
  obtain ⟨B, _, hb⟩ := h.bounded_gaps
  refine ⟨B.toNat, ?_⟩
  intro m d hmd
  have h₁ := hb _ _ hmd
  have h₂ := hmd.2.2.1
  omega

/-- A window enlarged by k transports the cut test at every offset up to k,
in the direct or reflected direction according to the original comparison. -/
theorem Recognizes.offsets {k : ℕ} (hP : Recognizes ρ r P) (he : Same ρ (r + k) x y) :
    (∀ i : ℤ, i.natAbs ≤ k → (P (x + i) ↔ P (y + i))) ∨
    (∀ i : ℤ, i.natAbs ≤ k → (P (x + i) ↔ P (y - i))) := by
  have hp := he.parity
  rcases he with hs | hs
  · left
    intro i hi
    refine hP _ _ (Or.inl ⟨by omega, ?_⟩)
    intro j hj
    rw [add_assoc, add_assoc]
    exact hs.2 (i + j) (by omega)
  · right
    intro i hi
    refine hP _ _ (Or.inr ⟨by omega, ?_⟩)
    intro j hj
    rw [add_assoc, show y - i - j = y - (i + j) by omega]
    exact hs.2 (i + j) (by omega)

/-- A reflected copy of an old tile exchanges the endpoints. -/
theorem Recognizes.transfer_tile {k : ℕ} {d : ℤ} (hP : Recognizes ρ r P)
    (he : Same ρ (r + k) x y) (hn : Next P (x - d) (x + d)) (hd : d.natAbs ≤ k) :
    Next P (y - d) (y + d) := by
  obtain ⟨hl, hr, hpos, hgap⟩ := hn
  rcases hP.offsets he with h | h
  · have ha := h (-d) (by omega)
    rw [show x + -d = x - d by omega, show y + -d = y - d by omega] at ha
    refine ⟨ha.mp hl, (h d hd).mp hr, by omega, ?_⟩
    intro t h₁ h₂ ht
    have hh := h (t - y) (by omega)
    rw [show y + (t - y) = t by omega] at hh
    exact hgap (x + (t - y)) (by omega) (by omega) (hh.mpr ht)
  · have ha := h (-d) (by omega)
    rw [show x + -d = x - d by omega, show y - -d = y + d by omega] at ha
    refine ⟨(h d hd).mp hr, ha.mp hl, by omega, ?_⟩
    intro t h₁ h₂ ht
    have hh := h (y - t) (by omega)
    rw [show y - (y - t) = t by omega] at hh
    exact hgap (x + (y - t)) (by omega) (by omega) (hh.mpr ht)

theorem Cuts.midpoint_rule (h : Cuts ρ P r) : ∃ k, Recognizes ρ k (Midpoint P) := by
  obtain ⟨k, hk⟩ := h.frequent.radius_bound
  refine ⟨r + k, ?_⟩
  intro x y he
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, h.rule.transfer_tile he hd (hk x d hd)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, h.rule.transfer_tile he.symm hd (hk y d hd)⟩

/-- Both orientations of old tiles recur with bounded gaps between their midpoints. -/
theorem Cuts.oriented_midpoints (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (b : Bool) :
    Syndetic (fun m => Midpoint P m ∧ ρ m = b) := by
  obtain ⟨k, hk⟩ := h.midpoint_rule
  obtain ⟨m, hm⟩ := h.exists_midpoint
  by_cases hb : ρ m = b
  · refine (hρ.copies k m).mono ?_
    intro t ht
    exact ⟨(hk m t (Or.inl ht)).mp hm, ht.center.symm.trans hb⟩
  · have hflip : ∀ a c : Bool, a ≠ c → (!a) = c := by
      intro a c
      cases a <;> cases c <;> simp
    refine (hρ.mirrors k m).mono ?_
    intro t ht
    refine ⟨(hk m t (Or.inr ht)).mp hm, ?_⟩
    rw [← hflip _ _ hb, ht.center, Bool.not_not]

/-- Two old tiles, in physical left-to-right order, with sign b and full
endpoint gaps greater than D. -/
def AlignedPair (ρ : Labels) (P : ℤ → Prop) (b : Bool) (D x y : ℤ) : Prop :=
  ∃ u d v e : ℤ, Next P (u - d) (u + d) ∧ Next P (v - e) (v + e) ∧
    ρ u = b ∧ ρ v = b ∧ x + D < u - d ∧ u + d + D < v - e ∧ v + e + D < y

/-- A length threshold uniform over the two choices of orientation. -/
theorem Cuts.aligned_pair (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (D : ℤ) (hD : 0 ≤ D) :
    ∃ L : ℤ, 0 < L ∧ ∀ b x y, x + L ≤ y → AlignedPair ρ P b D x y := by
  obtain ⟨k, hk⟩ := h.frequent.radius_bound
  obtain ⟨B, hB, hf⟩ := h.oriented_midpoints hρ false
  obtain ⟨C, hC, ht⟩ := h.oriented_midpoints hρ true
  have hs : ∀ (b : Bool) (a : ℤ), ∃ t : ℤ,
      a ≤ t ∧ t < a + (B + C) ∧ Midpoint P t ∧ ρ t = b := by
    intro b a
    cases b with
    | false =>
      obtain ⟨t, h₁, h₂, hh⟩ := hf a
      exact ⟨t, h₁, by omega, hh⟩
    | true =>
      obtain ⟨t, h₁, h₂, hh⟩ := ht a
      exact ⟨t, h₁, by omega, hh⟩
  refine ⟨2 * (B + C) + 3 * D + 4 * (k : ℤ) + 4, by omega, ?_⟩
  intro b x y hxy
  obtain ⟨u, h₁, h₂, ⟨d, hud⟩, hu⟩ := hs b (x + D + (k : ℤ) + 1)
  obtain ⟨v, h₃, h₄, ⟨e, hve⟩, hv⟩ := hs b (u + D + 2 * (k : ℤ) + 1)
  have hd := hk u d hud
  have he := hk v e hve
  exact ⟨u, d, v, e, hud, hve, hu, hv, by omega, by omega, by omega⟩

/-- Coarsen so each new tile has the two required old tiles with the same sign
as its midpoint. If the sign is negative their order in oriented coordinates
is the reverse of their physical order. -/
theorem Cuts.coarsen_aligned (h : Cuts ρ P r) (hρ : QuasiPeriodic ρ) (D : ℤ) (hD : 0 ≤ D) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ρ Q s ∧ (∀ t, Q t → P t) ∧
      ∀ x y, Next Q x y → AlignedPair ρ P (ρ ((x + y) / 2)) D x y := by
  obtain ⟨L, _, hl⟩ := h.aligned_pair hρ D hD
  obtain ⟨Q, s, hc, sub, _, _, hbound⟩ := h.coarsen hρ L.toNat
  refine ⟨Q, s, hc, sub, ?_⟩
  intro x y hxy
  have ht := (hbound x y hxy).1
  exact hl _ x y (by omega)

end Midpoints

section RealOccurrences

/-- A bounded gap measured in half-grid sites gives a bounded gap in real
coordinates with an arbitrary real initial point. -/
theorem Syndetic.real_occurrences (h : Syndetic P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, ∃ i : ℤ, P i ∧ a ≤ (i : ℝ) / 2 ∧
      (i : ℝ) / 2 ≤ a + B := by
  obtain ⟨M, hM, hs⟩ := h
  refine ⟨((M : ℝ) + 1) / 2, by positivity, ?_⟩
  intro a
  obtain ⟨i, hi, hi', hpi⟩ := hs ⌈2 * a⌉
  have hm : (⌈2 * a⌉ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hn : (i : ℝ) < (⌈2 * a⌉ : ℝ) + (M : ℝ) := by exact_mod_cast hi'
  exact ⟨i, hpi, by linarith [Int.le_ceil (2 * a)],
    by linarith [Int.ceil_lt_add_one (2 * a)]⟩

/-- Supply the bounded-gap premise of the trajectory argument for any two
predicates that transfer along direct and reversed occurrences of a window.
The maps in physical coordinates are y ↦ y+t and y ↦ c-y, respectively. -/
theorem QuasiPeriodic.real_copies (hρ : QuasiPeriodic ρ) (r : ℕ) (v : ℝ)
    (T C : ℝ → Prop)
    (ht : ∀ i : ℤ, Straight ρ r 0 i → T ((i : ℝ) / 2))
    (hc : ∀ i : ℤ, Reversed ρ r 0 i → C ((i : ℝ) / 2)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, ∃ t c : ℝ,
      v + t ∈ Set.Icc a (a + R) ∧ c - v ∈ Set.Icc a (a + R) ∧ T t ∧ C c := by
  obtain ⟨B, hB, hstraight⟩ := (hρ.copies r 0).real_occurrences
  obtain ⟨D, hD, hreverse⟩ := (hρ.mirrors r 0).real_occurrences
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro a
  obtain ⟨i, hi, hi₁, hi₂⟩ := hstraight (a - v)
  obtain ⟨j, hj, hj₁, hj₂⟩ := hreverse (a + v)
  exact ⟨(i : ℝ) / 2, (j : ℝ) / 2, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ht i hi, hc j hj⟩

end RealOccurrences

#print axioms ternary_quasiPeriodic
#print axioms QuasiPeriodic.no_period
#print axioms QuasiPeriodic.mismatches
#print axioms QuasiPeriodic.uniform_separation
#print axioms QuasiPeriodic.finite_separation
#print axioms QuasiPeriodic.separated_types
#print axioms Cuts.both_signs
#print axioms Cuts.rare_marks
#print axioms Cuts.coarsen
#print axioms Recognizes.transfer_tile
#print axioms Cuts.midpoint_rule
#print axioms Cuts.oriented_midpoints
#print axioms Cuts.aligned_pair
#print axioms Cuts.coarsen_aligned
#print axioms QuasiPeriodic.real_copies

end K2179.Recurrence

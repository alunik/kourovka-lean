import K2179.Stages
import K2179.Baseline

/-!
# Regular assignments and motion witnesses on a tiled line

The window of a unit determines the window of its containing tile,
in the same comparison direction. A parameter read at the midpoint
in the tile's own direction therefore gives a finite window rule on
the actual line, including reflected units and their endpoints.
-/

namespace K2179.Stages

open K2179.Recurrence K2179.Selectors K2179.Units
open K2179.Insert (X)
open K2179.Split (value value_onto mirror mirror_mirror value_mirror)

noncomputable section

/-- Parameters are read at doubled coordinates in the direction supplied
by the sign of the midpoint. -/
def Regular (q : Values) : Prop :=
  ∃ r : ℕ, ∀ m m' : ℤ,
    word ternary r ⟨m, ternary m⟩ = word ternary r ⟨m', ternary m'⟩ → q m = q m'

variable {G : Grid} {P : ℤ → Prop} {r R : ℕ} {q : Values}

private theorem unique_tile {a b c d t : ℤ}
    (ha : Next P (a - c) (a + c)) (hb : Next P (b - d) (b + d))
    (h₁ : a - c < t) (h₂ : t < a + c)
    (h₃ : b - d < t) (h₄ : t < b + d) : a = b := by
  have hl : a - c = b - d := by
    rcases lt_trichotomy (a - c) (b - d) with h | h | h
    · exact (ha.2.2.2 _ h (by omega) hb.1).elim
    · exact h
    · exact (hb.2.2.2 _ h (by omega) ha.1).elim
  have hr : a + c = b + d := by
    rcases lt_trichotomy (a + c) (b + d) with h | h | h
    · exact (hb.2.2.2 _ (by omega) h ha.2.1).elim
    · exact h
    · exact (ha.2.2.2 _ (by omega) h hb.2.1).elim
  omega

/-- The comparison is direct for b = true and reflected for b = false.
The target midpoint is identified using both cuts surrounding the unit. -/
theorem Tiling.centred_windows (hG : Tiling G P r R) (s : ℕ) :
    ∃ D : ℕ, ∀ (n m : ℤ) (b : Bool),
      word ternary D ⟨2*n+1, true⟩ = word ternary D ⟨2*m+1, b⟩ →
      G.tile m = (if b then 2*m+1+(G.tile n-(2*n+1)) else 2*m+1-(G.tile n-(2*n+1))) ∧
      word ternary s ⟨G.tile n, true⟩ = word ternary s ⟨G.tile m, b⟩ := by
  obtain ⟨k, hk⟩ := hG.cuts.frequent.radius_bound
  refine ⟨s + r + k + k, ?_⟩
  intro n m b h
  obtain ⟨d, hd, hl, hu⟩ := hG.centres n
  have hdk := hk _ _ hd
  let i := G.tile n - (2*n+1)
  let t := if b then 2*m+1+i else 2*m+1-i
  have hi : i.natAbs ≤ k := by dsimp [i]; omega
  have hw := word_slide (i := i) (s := s + r + k) h (by omega)
  have sx : (⟨2*n+1, true⟩ : Occ).slide i = ⟨G.tile n, true⟩ := by
    simp [Occ.slide, Occ.atOffset, i]
  have sy : (⟨2*m+1, b⟩ : Occ).slide i = ⟨t, b⟩ := rfl
  rw [sx, sy] at hw
  have hs : Same ternary (r+k) (G.tile n) t :=
    word_same (word_shrink hw (s := r+k) (by omega))
  have ht := hG.cuts.rule.transfer_tile hs hd hdk
  obtain ⟨d', hd', hl', hu'⟩ := hG.centres m
  have hmid : t = G.tile m := by
    refine unique_tile (t := 2*m+1) ht hd' ?_ ?_ (by omega) (by omega)
    · dsimp [t, i]; split <;> omega
    · dsimp [t, i]; split <;> omega
  rw [hmid] at hw
  exact ⟨hmid.symm, word_shrink hw (by omega)⟩

private theorem reorient {u v : ℤ} {b : Bool}
    (h : word ternary r ⟨u, true⟩ = word ternary r ⟨v, b⟩) (c : Bool) :
    word ternary r ⟨u, c⟩ = word ternary r ⟨v, if b then c else !c⟩ := by
  obtain ⟨hp, hs⟩ := word_eq.mp h
  refine word_eq.mpr ⟨hp, ?_⟩
  intro j hj
  cases c
  · have he := congrArg Bool.not (hs (-j) (by omega))
    cases b <;> simpa [Selectors.sign, sub_eq_add_neg] using he
  · cases b <;> exact hs j hj

/-- All data used by a unit agree in the two tile coordinates. -/
def UnitRule (G : Grid) (q : Values) (D : ℕ) : Prop :=
  ∀ (n m : ℤ) (b : Bool),
    word ternary D ⟨2*n+1, true⟩ = word ternary D ⟨2*m+1, b⟩ →
    G.tile m = (if b then 2*m+1+(G.tile n-(2*n+1)) else 2*m+1-(G.tile n-(2*n+1))) ∧
    G.pos m = (if b then G.pos n else !(G.pos n)) ∧
    G.letter n = G.letter m ∧ q (G.tile n) = q (G.tile m)

theorem Good.unit_rule (hG : Good G) (hq : Regular q) : ∃ D, UnitRule G q D := by
  obtain ⟨P, r, R, hg⟩ := hG
  obtain ⟨s, hs⟩ := hq
  obtain ⟨D, hd⟩ := hg.centred_windows s
  refine ⟨max D R, ?_⟩
  intro n m b h
  obtain ⟨hc, hm⟩ := hd n m b (word_shrink h (le_max_left _ _))
  have h₀ := (word_eq.mp hm).2 0 (by simp)
  have ht : ternary (G.tile m) =
      (if b then ternary (G.tile n) else !(ternary (G.tile n))) := by
    cases b
    · simpa [Selectors.sign] using congrArg Bool.not h₀.symm
    · simpa [Selectors.sign] using h₀.symm
  have hp : G.pos m = (if b then G.pos n else !(G.pos n)) := by
    rw [hg.direction, hg.direction, ht]
  refine ⟨hc, hp, hg.finite_rule n m ?_, hs _ _ ?_⟩
  · unfold occurs
    rw [hp]
    exact reorient (word_shrink h (le_max_right _ _)) (G.pos n)
  · rw [ht]
    exact reorient hm (ternary (G.tile n))

/-! ## The real action, including shared endpoints -/

private theorem cell_rep (x : ℝ) (b : Bool) : ∃ z : X, cell ⌊x⌋ b z = x := by
  obtain ⟨z, hz⟩ := value_onto (t := x - (⌊x⌋ : ℝ))
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one x]⟩
  cases b
  · exact ⟨mirror z, by simp [cell, hz]⟩
  · exact ⟨z, by simp [cell, hz]⟩

private theorem extra_transport {Q Q' : Values} {m : ℤ} {x : ℝ} {φ : ℝ → ℝ}
    (hl : G.letter ⌊x⌋ = G.letter m) (he : Q (G.tile ⌊x⌋) = Q' (G.tile m))
    (hc : ∀ z : X, cell m (G.pos m) z = φ (cell ⌊x⌋ (G.pos ⌊x⌋) z)) :
    G.extra Q' (φ x) = φ (G.extra Q x) := by
  obtain ⟨z, hz⟩ := cell_rep x (G.pos ⌊x⌋)
  calc
    _ = G.extra Q' (cell m (G.pos m) z) := by rw [hc, hz]
    _ = φ (G.extra Q (cell ⌊x⌋ (G.pos ⌊x⌋) z)) := by rw [G.act, G.act, hl, he, hc]
    _ = _ := by rw [hz]

private theorem unit_distance {M x : ℝ} {N : ℕ} {a : ℤ}
    (hN : 2 * M + 1 ≤ (N : ℝ)) (hx : |x - (a : ℝ) / 2| ≤ M) :
    (2 * ⌊x⌋ + 1 - a).natAbs ≤ N := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  have lo : -(N : ℤ) ≤ 2 * ⌊x⌋ + 1 - a := by
    exact_mod_cast (show -(N : ℝ) ≤ 2 * (⌊x⌋ : ℝ) + 1 - a by linarith [Int.lt_floor_add_one x])
  have hi : 2 * ⌊x⌋ + 1 - a ≤ (N : ℤ) := by
    exact_mod_cast (show 2 * (⌊x⌋ : ℝ) + 1 - a ≤ (N : ℝ) by linarith [Int.floor_le x])
  omega

/-- A local comparison of two line maps, one for each chosen centre.
For a constant family of maps this is exactly Baseline.RuleAt. -/
def AtCentres (f : ℤ → Line) (M : ℝ) (r : ℕ) : Prop :=
  ∀ (a b : ℤ) (x : ℝ), |x - (a : ℝ) / 2| ≤ M →
    (Straight ternary r a b →
      f b (x + ((b : ℝ) - a) / 2) = f a x + ((b : ℝ) - a) / 2) ∧
    (Reversed ternary r a b →
      f b (((b : ℝ) + a) / 2 - x) = ((b : ℝ) + a) / 2 - f a x)

/-- The parameter at the distinguished centre can be assigned independently
of its baseline value. Only equality between the paired assignments matters. -/
theorem UnitRule.extra_local {D N : ℕ} {M : ℝ} (hu : UnitRule G q D)
    (hN : 2 * M + 1 ≤ (N : ℝ)) (Q : ℤ → Values)
    (rel : ∀ a b i j, q i = q j → (i = a ↔ j = b) → Q a i = Q b j) :
    AtCentres (fun a => G.extra (Q a)) M (D + N) := by
  intro a b x hx
  have near := unit_distance hN hx
  constructor
  · intro e
    have parity := e.1
    let k := (b - a) / 2
    have hk : 2 * k = b - a := by dsimp [k]; omega
    have hkr : 2 * (k : ℝ) = (b : ℝ) - a := by exact_mod_cast hk
    have st : Straight ternary D (2*⌊x⌋+1) (2*(⌊x⌋+k)+1) := by
      refine ⟨by omega, ?_⟩
      intro i hi
      have eq := e.2 (2*⌊x⌋+1-a+i) (by omega)
      rw [show a + (2*⌊x⌋+1-a+i) = 2*⌊x⌋+1+i by omega,
          show b + (2*⌊x⌋+1-a+i) = 2*(⌊x⌋+k)+1+i by omega] at eq
      exact eq
    obtain ⟨ht, hp, hl, he⟩ := hu ⌊x⌋ (⌊x⌋+k) true (straight_iff_frontWord.mp st)
    change G.pos (⌊x⌋+k) = G.pos ⌊x⌋ at hp
    simp only [↓reduceIte] at ht
    have hQ := rel a b _ _ he (by omega)
    apply extra_transport (φ := fun z => z + ((b : ℝ) - a) / 2) hl hQ
    intro z
    simp only [cell, hp, Int.cast_add]
    linarith
  · intro e
    have parity := e.1
    let k := (b + a) / 2
    have hk : 2 * k = b + a := by dsimp [k]; omega
    have hkr : 2 * (k : ℝ) = (b : ℝ) + a := by exact_mod_cast hk
    have rev : Reversed ternary D (2*⌊x⌋+1) (2*(k-⌊x⌋-1)+1) := by
      refine ⟨by omega, ?_⟩
      intro i hi
      have eq := e.2 (2*⌊x⌋+1-a+i) (by omega)
      rw [show a + (2*⌊x⌋+1-a+i) = 2*⌊x⌋+1+i by omega,
          show b - (2*⌊x⌋+1-a+i) = 2*(k-⌊x⌋-1)+1-i by omega] at eq
      exact eq
    obtain ⟨ht, hp, hl, he⟩ := hu ⌊x⌋ (k-⌊x⌋-1) false (reversed_iff_backWord.mp rev)
    change G.pos (k-⌊x⌋-1) = !(G.pos ⌊x⌋) at hp
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    have hQ := rel a b _ _ he (by omega)
    apply extra_transport (φ := fun z => ((b : ℝ) + a) / 2 - z) hl hQ
    intro z
    cases hd : G.pos ⌊x⌋ <;> simp [cell, hp, hd, value_mirror] <;> linarith

theorem Good.extra_rule (hG : Good G) (hq : Regular q) : Baseline.Rule ternary (G.extra q) := by
  obtain ⟨D, hu⟩ := hG.unit_rule hq
  refine ⟨⟨1, by norm_num, bounded (G.maps q)⟩, ?_⟩
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M + 1)
  exact ⟨D + N, hu.extra_local hN.le (fun _ => q) (fun _ _ _ _ h _ => h)⟩

theorem Good.extra_update (hG : Good G) (hq : Regular q) (M : ℝ) :
    ∃ r, ∀ p : Parameter,
      AtCentres (fun a => G.extra (Function.update q a p)) M r := by
  obtain ⟨D, hu⟩ := hG.unit_rule hq
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M + 1)
  refine ⟨D + N, fun p => hu.extra_local hN.le (fun a => Function.update q a p) ?_⟩
  intro a b i j he hf
  by_cases hi : i = a
  · rw [hi, hf.mp hi, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne (mt hf.mpr hi), he]

namespace Alphabet

variable (A : Alphabet)

theorem tuple_rule (hG : Good G) (hq : Regular q) (i : Fin A.d) :
    Baseline.Rule ternary (A.tuple G q i) := by
  obtain ⟨k, rfl⟩ := A.index.surjective i
  cases k with
  | none => rw [A.extra]; exact hG.extra_rule hq
  | some k => rw [A.static]; exact Baseline.generator_rule A.generators k

theorem witnesses_at (hG : Good G) (hq : Regular q) {w : K2179.Word A.d} {x : ℝ}
    (hm : K2179.eval (A.tuple G q) w x ≠ x) :
    ∃ H : ℝ, 0 < H ∧ Barriers.Witnesses
      (Barriers.signed (fun i : Fin A.d × Bool => !i.2) (fun i => A.tuple G q i.1)) w H :=
  Baseline.free_witnesses ternary_quasiPeriodic (A.tuple_rule hG hq) hm

theorem witnesses (hG : Good G) (hq : Regular q) {w : K2179.Word A.d}
    (hm : K2179.eval (A.tuple G q) w ≠ 1) :
    ∃ H : ℝ, 0 < H ∧ Barriers.Witnesses
      (Barriers.signed (fun i : Fin A.d × Bool => !i.2) (fun i => A.tuple G q i.1)) w H := by
  have h : ∃ x : ℝ, K2179.eval (A.tuple G q) w x ≠ x := by
    by_contra! hf
    exact hm (DFunLike.ext _ _ hf)
  obtain ⟨x, hx⟩ := h
  exact A.witnesses_at hG hq hx

end Alphabet

#print axioms Tiling.centred_windows
#print axioms Good.unit_rule
#print axioms Good.extra_rule
#print axioms Good.extra_update
#print axioms Alphabet.tuple_rule
#print axioms Alphabet.witnesses

end
end K2179.Stages

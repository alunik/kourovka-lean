import Dual.Basic

/-!
We assemble disjointly supported functions whose values gain powers of two.
If every piece were detected, we could encode every subset of ℕ by an integer.
-/

noncomputable section
open Filter Set
namespace MaxDual

/-- An ultrafilter either sees one piece or sees zero modulo every power of two. -/
private theorem assemble (A : ℕ → Set ℕ)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (g : ℕ → G)
    (hg : ∀ n i, (2 : ℤ)^n ∣ (g n).val i) :
    ∃ f : G, (∀ n i, i ∈ A n → f.val i = (g n).val i) ∧
      (∀ i, (∀ n, i ∉ A n) → f.val i = 0) := by
  classical
  let v : ℕ → ℤ := fun i => if h : ∃ n, i ∈ A n then (g h.choose).val i else 0
  have onPiece (n i : ℕ) (hi : i ∈ A n) : v i = (g n).val i := by
    have h : ∃ j, i ∈ A j := ⟨n, hi⟩
    have eq : h.choose = n := by
      by_contra ne
      exact Set.disjoint_left.mp (hd ne) h.choose_spec hi
    simp only [v, dite_eq_left h, eq]
  have off (i : ℕ) (hi : ∀ n, i ∉ A n) : v i = 0 :=
    dite_eq_right (not_exists.mpr hi)
  have mem : v ∈ G := by
    intro U
    by_cases seen : ∃ n, A n ∈ U
    · obtain ⟨n, hn⟩ := seen
      refine ⟨ev U (g n), fun k => ?_⟩
      filter_upwards [show A n ∈ (U : Filter ℕ) from hn, ev_spec U (g n) k] with i hi hgi
      rwa [onPiece n i hi]
    · refine ⟨0, fun k => ?_⟩
      have avoid : ∀ᶠ i in (U : Filter ℕ), ∀ n ∈ Set.Iio k, i ∉ A n := by
        apply (eventually_all_finite (Set.finite_Iio k)).mpr
        intro n _
        exact Ultrafilter.compl_mem_iff_notMem.mpr (fun hn => seen ⟨n, hn⟩)
      filter_upwards [avoid] with i hi
      rw [sub_zero]
      by_cases hit : ∃ n, i ∈ A n
      · obtain ⟨n, hn⟩ := hit
        have le : k ≤ n := le_of_not_gt (fun lt => hi n lt hn)
        rw [onPiece n i hn]
        exact (pow_dvd_pow (2 : ℤ) le).trans (hg n i)
      · rw [off i (not_exists.mp hit)]
        exact dvd_zero _
  exact ⟨⟨v, mem⟩, onPiece, off⟩

/-- The next exponent distinguishes the current nonzero image from any later tail. -/
private theorem exponents (h : G →+ ℤ) (f : ℕ → G) (hf : ∀ n, h (f n) ≠ 0) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ n, ¬ (2 : ℤ)^(r (n+1)) ∣ h (((2 : ℤ)^(r n)) • f n) := by
  have step (n t : ℕ) :
      ∃ u : ℕ, t < u ∧ ¬ (2 : ℤ)^u ∣ h (((2 : ℤ)^t) • f n) := by
    have ne : h (((2 : ℤ)^t) • f n) ≠ 0 := by
      rw [map_zsmul, zsmul_eq_mul]
      exact mul_ne_zero (by positivity) (hf n)
    obtain ⟨k, hk⟩ := not_forall.mp (mt (vanishes _) ne)
    exact ⟨max (t+1) k, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      fun d => hk ((pow_dvd_pow (2 : ℤ) (le_max_right _ _)).trans d)⟩
  choose next hnext hgap using step
  let r : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 next
  exact ⟨r, strictMono_nat_of_lt_succ (fun n => hnext n (r n)), fun n => hgap n (r n)⟩

/-- No infinite pairwise disjoint family can be detected by an integer homomorphism. -/
theorem no_disjoint (h : G →+ ℤ) (A : ℕ → Set ℕ)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ha : ∀ n, ∃ f : G, (∀ i, i ∉ A n → f.val i = 0) ∧ h f ≠ 0) : False := by
  classical
  choose f hs hf using ha
  obtain ⟨r, hr, gap⟩ := exponents h f hf
  let piece (S : Set ℕ) (n : ℕ) : G := if n ∈ S then ((2 : ℤ)^(r n)) • f n else 0
  have supported (S : Set ℕ) (n i : ℕ) (hi : i ∉ A n) : (piece S n).val i = 0 := by
    unfold piece
    split
    · change (2 : ℤ)^(r n) * (f n).val i = 0
      rw [hs n i hi, mul_zero]
    · rfl
  have divisible (S : Set ℕ) (n i k : ℕ) (le : k ≤ r n) :
      (2 : ℤ)^k ∣ (piece S n).val i := by
    unfold piece
    split
    · exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) le) ((f n).val i)
    · exact dvd_zero _
  choose F onPiece off using fun S => assemble A hd (piece S)
    (fun n i => divisible S n i n (hr.id_le n))
  have inject : Function.Injective (fun S => h (F S)) := by
    intro S T eq
    change h (F S) = h (F T) at eq
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      -- If the earlier choices agree, subtracting this one piece leaves only the tail.
      have d : (2 : ℤ)^(r (n+1)) ∣ h (piece S n) - h (piece T n) := by
        have d' : (2 : ℤ)^(r (n+1)) ∣ h ((piece S n - piece T n) - (F S - F T)) := by
          apply map_dvd
          intro i
          change (2 : ℤ)^(r (n+1)) ∣
            ((piece S n).val i - (piece T n).val i) - ((F S).val i - (F T).val i)
          by_cases hi : i ∈ A n
          · simp only [onPiece S n i hi, onPiece T n i hi, sub_self, dvd_zero]
          rw [supported S n i hi, supported T n i hi, sub_self, zero_sub, dvd_neg]
          by_cases hit : ∃ j, i ∈ A j
          · obtain ⟨j, hj⟩ := hit
            rw [onPiece S j i hj, onPiece T j i hj]
            rcases lt_trichotomy j n with lt | rfl | gt
            · simp only [piece, ih j lt, sub_self, dvd_zero]
            · exact False.elim (hi hj)
            · exact dvd_sub (divisible S j i _ (hr.monotone gt))
                (divisible T j i _ (hr.monotone gt))
          · simp only [off S i (not_exists.mp hit), off T i (not_exists.mp hit), sub_self,
              dvd_zero]
        simpa only [map_sub, eq, sub_self, sub_zero] using d'
      constructor
      · intro hS
        by_contra hT
        apply gap n
        simpa [piece, hS, hT] using d
      · intro hT
        by_contra hS
        apply gap n
        simpa [piece, hS, hT] using d
  exact Function.cantor_injective _ (Equiv.intEquivNat.injective.comp inject)

end MaxDual

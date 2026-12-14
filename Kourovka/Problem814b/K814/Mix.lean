import K814.Regular
import K814.Action

namespace K814

open scoped Classical

/-- Keep the coordinates not occupied by A. -/
noncomputable def unused {A : Type} (u : A → ℕ) (z : IVec) : IVec :=
  fun i => if Active u i then 0 else z i

variable {A G : Type} [Group A] [Group G] {u : A → ℕ} {w : G → ℕ}

/-- Combine the embedded element of A with the unused coordinates of G. -/
noncomputable def mix (B : Chart u) (C : Chart w) (f : A →* G) (z : IVec) : G :=
  f (B.d z) * C.d (unused u z)

/-- Express the mixed element in G's chart and preserve unused slots. -/
noncomputable def shift (B : Chart u) (C : Chart w) (f : A →* G) (z : IVec) : IVec :=
  fun i => z i + C.c (mix B C f z) i - C.c (C.d z) i

/-- Decoding the change of coordinates gives the mixed element. -/
theorem decode_shift (B : Chart u) (C : Chart w) (f : A →* G) (z : IVec) :
    C.d (shift B C f z) = mix B C f z := by
  apply C.inj
  funext i
  by_cases hi : Active w i
  · rw [C.active _ hi]
    unfold shift
    rw [C.active _ hi]
    abel
  · rw [C.inactive _ hi, C.inactive _ hi]

/-- Translation by A changes none of its unused slots. -/
theorem unused_regular (B : Chart u) (a : A) (z : IVec) :
    unused u (Regular B a z) = unused u z := by
  funext i
  by_cases hi : Active u i
  · simp [unused, hi]
  · simp [unused, hi, Regular, B.inactive _ hi]

theorem mix_regular (B : Chart u) (C : Chart w) (f : A →* G) (a : A) (z : IVec) :
    mix B C f (Regular B a z) = f a * mix B C f z := by
  unfold mix
  rw [decode_regular, unused_regular, map_mul, mul_assoc]

/-- For a level-preserving map, the coordinate change intertwines the two
regular actions on integer vectors. -/
theorem shift_regular (B : Chart u) (C : Chart w) (f : A →* G)
    (hf : ∀ x, w (f x) = u x) (a : A) (z : IVec) :
    shift B C f (Regular B a z) = Regular C (f a) (shift B C f z) := by
  funext i
  change Regular B a z i + C.c (mix B C f (Regular B a z)) i - C.c (C.d (Regular B a z)) i =
    shift B C f z i + C.c (f a * C.d (shift B C f z)) i - C.c (C.d (shift B C f z)) i
  rw [mix_regular, decode_shift]
  unfold shift
  by_cases hi : Active w i
  · rw [C.active _ hi, C.active _ hi]
    abel
  · have hu : ¬ Active u i := by
      rintro ⟨h0, x, hx⟩
      exact hi ⟨h0, f x, (hf x).trans hx⟩
    simp [Regular, C.inactive _ hi, B.inactive _ hu]

end K814

import K814.HallSplit

/-! # Extending a chart by a cyclic top coordinate -/

namespace K814.HallSplit
open scoped Classical

variable {G : Type} [Group G] {n : ℕ} {w : G → ℕ} {r : G → G → Prop}
    (D : HallSplit w n) (C : Chart D.wk)

def encode (x : G) (i : ℕ) : ℤ :=
  if i = n+1 then D.a x else C.c (D.tail x) i

def decode (z : IVec) : G := D.t ^ z (n+1) * (C.d z).val

theorem coord_top (x : G) : D.encode C x (n+1) = D.a x := by simp [encode]

theorem coord_other (x : G) {i : ℕ} (hi : i ≠ n+1) :
    D.encode C x i = C.c (D.tail x) i := ite_eq_right hi

theorem coord_one (i : ℕ) : D.encode C 1 i = 0 := by
  have h1 : D.a 1 = 0 := map_one D.f
  have eq : D.tail 1 = 1 := Subtype.ext (D.tail_low _ ((D.a_zero _).mp h1))
  simp [encode, h1, eq, C.one]

theorem tail_le (x : G) : D.wk (D.tail x) ≤ w x := by
  rcases le_total (w x) n with hx | hx
  · exact (congrArg w (D.tail_low x hx)).le
  · exact (D.bounded _).trans hx

theorem coord_above (x : G) (i : ℕ) (hi : w x < i) : D.encode C x i = 0 := by
  by_cases h : i = n+1
  · subst i
    rw [D.coord_top]
    exact (D.a_zero x).mpr (Nat.le_of_lt_succ hi)
  rw [D.coord_other C x h]
  exact C.above _ _ (lt_of_le_of_lt (D.tail_le x) hi)

theorem coord_lead (hw : Indexing r (n+1) w) (x : G) (hx : x ≠ 1) :
    D.encode C x (w x) ≠ 0 := by
  by_cases h : w x = n+1
  · rw [h, D.coord_top]
    exact fun e => by have := (D.a_zero x).mp e; omega
  have low : w x ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne (hw.bounded x) h)
  have eq := D.tail_low x low
  have nz : D.tail x ≠ 1 := fun e => hx (eq.symm.trans (congrArg Subtype.val e))
  have lev : D.wk (D.tail x) = w x := congrArg w eq
  rw [D.coord_other C x h, ← lev]
  exact C.lead _ nz

theorem decode_encode (x : G) : D.decode C (D.encode C x) = x := by
  have hid : C.d (D.encode C x) = C.d (C.c (D.tail x)) := by
    apply C.d_congr
    rintro i ⟨_, u, rfl⟩
    exact D.coord_other C x (Nat.ne_of_lt (Nat.lt_succ_of_le (D.bounded u)))
  unfold decode
  rw [D.coord_top, hid, C.dc, D.split_tail]

theorem active_iff (hw : Indexing r (n+1) w) {i : ℕ} (hi : i ≠ n+1) :
    Active D.wk i ↔ Active w i := by
  constructor
  · rintro ⟨nz, x, hx⟩
    exact ⟨nz, x.val, hx⟩
  · rintro ⟨nz, x, hx⟩
    have low : w x ≤ n := by have := hw.bounded x; omega
    exact ⟨nz, ⟨x, (D.below x).mpr low⟩, hx⟩

theorem encode_decode (hw : Indexing r (n+1) w) (z : IVec) (i : ℕ) :
    D.encode C (D.decode C z) i = if Active w i then z i else 0 := by
  by_cases hi : i = n+1
  · subst i
    have active : Active w (n+1) := ⟨Nat.succ_ne_zero _, D.t, D.top hw⟩
    rw [D.coord_top, ite_eq_left active, decode, D.a_mul, D.a_pow, D.a_ker, add_zero]
  rw [D.coord_other C _ hi, decode, D.tail_split, C.cd, D.active_iff hw hi]

theorem coord_sum (s : ISeries r) (hw : Indexing r (n+1) w)
    (x y : G) (i : ℕ) (h : w x ≤ i ∨ w y ≤ i) :
    D.encode C (x*y) i = D.encode C x i + D.encode C y i := by
  by_cases hi : i = n+1
  · subst i
    rw [D.coord_top, D.coord_top, D.coord_top, D.a_mul]
  rw [D.coord_other C _ hi, D.coord_other C x hi, D.coord_other C y hi, D.tail_mul]
  by_cases hx : D.wk (D.tail x) ≤ i
  · have hx' : D.wk (D.shift (D.a y) (D.tail x)) ≤ i := by
      rw [D.shift_level s hw]
      exact hx
    rw [C.sum _ _ i (Or.inl hx'), D.shift_coord s hw C _ _ _ hx]
  · have hy := h.resolve_left (fun le => hx ((D.tail_le x).trans le))
    have le : i ≤ n := (lt_of_not_ge hx).le.trans (D.bounded _)
    rw [(D.a_zero y).mpr (hy.trans le), D.shift_zero]
    exact C.sum _ _ _ (Or.inr ((D.tail_le y).trans hy))

variable {X J : Type} {v : J → X → ℚ}

private theorem tail_pol (x : X → G) {i : ℕ}
    (hx : ∀ j, i < j → Pol v (fun t => (D.encode C (x t) j : ℚ))) :
    ∀ j, i < j → Pol v (fun t => (C.c (D.tail (x t)) j : ℚ)) := by
  intro j hj
  by_cases h : j = n+1
  · have zero (z : D.K) : C.c z (n+1) = 0 :=
      C.above z _ (Nat.lt_succ_of_le (D.bounded z))
    simp only [h, zero, Int.cast_zero]
    exact Pol.const _
  simpa only [D.coord_other C _ h] using hx j hj

/-- The product correction in a lower coordinate is the sum of the correction
from conjugating the first kernel element and the correction from multiplying
the two kernel elements after that conjugation. -/
theorem coord_corr (it : IterateLaw) (s : ISeries r) (hw : Indexing r (n+1) w)
    (v : J → X → ℚ) (x y : X → G) (i : ℕ)
    (hx : ∀ j, i < j → Pol v (fun t => (D.encode C (x t) j : ℚ)))
    (hy : ∀ j, i < j → Pol v (fun t => (D.encode C (y t) j : ℚ))) :
    Pol v (fun t => (D.encode C (x t * y t) i : ℚ) -
        D.encode C (x t) i - D.encode C (y t) i) := by
  by_cases hi : i < n+1
  · let u := fun t => D.tail (x t)
    let z := fun t => D.tail (y t)
    let b := fun t => D.a (y t)
    have hb : Pol v (fun t => (b t : ℚ)) := by
      simpa only [D.coord_top] using hy (n+1) hi
    have hu : ∀ j, i < j → Pol v (fun t => (C.c (u t) j : ℚ)) := D.tail_pol C x hx
    have hz : ∀ j, i < j → Pol v (fun t => (C.c (z t) j : ℚ)) := D.tail_pol C y hy
    have diff (j : ℕ) (hj : i ≤ j) :
        Pol v (fun t => (C.c (D.shift (b t) (u t)) j : ℚ) - C.c (u t) j) :=
      it (s.pull D.K.subtype D.K.subtype_injective) (D.indexing hw) C D.shift D.shift_zero
        (fun m => D.shift_add m 1) (D.shift_mul 1) (D.shift_level s hw 1)
        (D.shift_coord s hw C 1) v u b j hb (fun k h => hu k (lt_of_le_of_lt hj h))
    have shifted (j : ℕ) (hj : i < j) :
        Pol v (fun t => (C.c (D.shift (b t) (u t)) j : ℚ)) := by
      simpa only [sub_add_cancel] using (diff j hj.le).add (hu j hj)
    have prod := C.corr v (fun t => D.shift (b t) (u t)) z i shifted hz
    simp only [D.coord_other C _ hi.ne, D.tail_mul]
    convert prod.add (diff i le_rfl) using 1
    funext t
    dsimp only [u, z, b]
    ring
  · have add (t : X) := D.coord_sum C s hw (x t) (y t) i
      (Or.inl ((hw.bounded _).trans (le_of_not_gt hi)))
    simp only [add, Int.cast_add, add_sub_cancel_left, sub_self]
    exact Pol.const _

def extend (it : IterateLaw) (s : ISeries r) (hw : Indexing r (n+1) w) : Chart w where
  c := D.encode C
  d := D.decode C
  one := D.coord_one C
  dc := D.decode_encode C
  cd := D.encode_decode C hw
  above := D.coord_above C
  lead := D.coord_lead C hw
  sum := D.coord_sum C s hw
  corr := D.coord_corr C it s hw

end K814.HallSplit

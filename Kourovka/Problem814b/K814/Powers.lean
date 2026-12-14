import K814.SumPoly
import K814.Iter

namespace K814
variable {G : Type} [Group G] {w : G → ℕ} {n : ℕ} {r : G → G → Prop}
variable {X J : Type} {v : J → X → ℚ}

theorem Indexing.mul_le (hw : Indexing r n w) (s : ISeries r) (x y : G)
    {k : ℕ} (hx : w x ≤ k) (hy : w y ≤ k) : w (x*y) ≤ k := by
  rcases s.total x y with h|h
  · exact ((hw.level _ _).mp (s.mul h (s.refl _))).trans hy
  · exact ((hw.level _ _).mp (s.mul (s.refl _) h)).trans hx

theorem Indexing.pow_le (hw : Indexing r n w) (s : ISeries r) (x : G) (a : ℤ) :
    w (x^a) ≤ w x := by
  by_cases h : a = 0
  · rw [h,zpow_zero,(hw.zero 1).mpr rfl]; exact Nat.zero_le _
  exact (hw.level _ _).mp (s.zpowLevel _ _ h).1

theorem Chart.zcoord (C : Chart w) (x : G) {i : ℕ} (hx : w x ≤ i) (a : ℤ) :
    C.c (x ^ a) i = a * C.c x i := by
  induction a using Int.induction_on with
  | zero => simp [C.one]
  | succ n ih => rw [zpow_add,zpow_one,C.sum _ _ _ (Or.inr hx),ih]; ring
  | pred n ih =>
    have h := C.sum (x ^ (-(n : ℤ)-1)) x i (Or.inr hx)
    rw [← zpow_add_one,sub_add_cancel,ih] at h
    rw [sub_mul,one_mul]; omega

theorem Chart.pow_pol (C : Chart w) (hw : Indexing r n w) (x : G) (a : X → ℤ)
    (hp : Pol v (fun t => (a t : ℚ))) (i : ℕ) :
    Pol v (fun t => (C.c (x ^ (a t)) i : ℚ)) := by
  let v₀ : Empty → Unit → ℚ := fun e => nomatch e
  have all (k j : ℕ) (hj : n < j+k) :
      Pol (sv v₀) (fun p => (C.c (x ^ p.1) j : ℚ)) := by
    induction k generalizing j with
    | zero =>
      have hh : ∀ z : ℤ, C.c (x ^ z) j = 0 :=
        fun z => C.above _ _ (lt_of_le_of_lt (hw.bounded _) (by omega))
      simp only [hh,Int.cast_zero]
      exact Pol.const _
    | succ k ih =>
      apply pol_rec (v := v₀) (fun m _ => (C.c (x ^ m) j : ℚ))
      · have hh := C.corr (sv v₀) (fun p => x ^ p.1) (fun _ => x) j
          (fun l hl => ih l (by omega)) (fun _ _ => Pol.const _)
        simpa only [zpow_add_one,sub_add_cancel] using hh.add (Pol.const (C.c x j : ℚ))
      · exact Pol.const _
  apply (all (n+1) i (by omega)).subst (w := v) (fun t => (a t, ()))
  rintro (_|e)
  · exact hp
  · exact e.elim

theorem Chart.pol_mul (C : Chart w) (x y : X → G) (i : ℕ)
    (hx : ∀ j, i ≤ j → Pol v (fun t => (C.c (x t) j : ℚ)))
    (hy : ∀ j, i ≤ j → Pol v (fun t => (C.c (y t) j : ℚ))) :
    Pol v (fun t => (C.c (x t * y t) i : ℚ)) := by
  have q := C.corr v x y i (fun j h => hx j h.le) (fun j h => hy j h.le)
  simpa only [sub_add_cancel] using (q.add (hy i le_rfl)).add (hx i le_rfl)

end K814

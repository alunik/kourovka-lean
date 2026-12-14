import K814.Strip
namespace K814

/-- Iterate a level-preserving endomorphism acting trivially on the jumps.
Successive differences depend only on coordinates already treated. -/
theorem iterate_law : IterateLaw := by
  intro G _ w n r sr hw C F h₀ hs hm hp he X J v x b i hb hx
  let f : G →* G :=
    { toFun := F 1
      map_one' := (hw.zero _).mp ((hp _).trans ((hw.zero _).mpr rfl))
      map_mul' := hm }
  have all (k j : ℕ) (hij : i ≤ j) (hj : n < j+k) :
      Pol (sv v) (fun p => (C.c (F p.1 (x p.2)) j : ℚ) - C.c (x p.2) j) := by
    induction k generalizing j with
    | zero =>
      have h (y : G) := C.above y j (lt_of_le_of_lt (hw.bounded y) (by omega))
      simp only [h,sub_self]
      exact Pol.const _
    | succ k ih =>
      apply pol_rec (v := v) (fun m t => (C.c (F m (x t)) j : ℚ) - C.c (x t) j)
      · have hx' (l : ℕ) (hl : j < l) :
            Pol (sv v) (fun p => (C.c (F p.1 (x p.2)) l : ℚ)) := by
          have h := (hx l (by omega)).subst (w := sv v) Prod.snd (fun t => Pol.var (some t))
          simpa only [sub_add_cancel] using (ih l (by omega) (by omega)).add h
        have h := strip sr hw hw C C f j 1
          (fun y hy => by rw [one_mul]; exact congrArg Int.cast (he y j hy))
          (fun p : ℤ × X => F p.1 (x p.2)) hx' hp
        simp only [hs,sub_sub_sub_cancel_right]
        simp only [one_mul] at h; exact h
      · simp only [h₀,sub_self]
        exact Pol.const _
  apply (all (n+1) i le_rfl (by omega)).subst (w := v) (fun t => (b t, t))
  rintro (_|j)
  · exact hb
  · exact Pol.var j

end K814

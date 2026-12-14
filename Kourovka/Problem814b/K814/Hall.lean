import K814.HallChart

/-! # Polynomial coordinates by induction on the number of available levels -/

namespace K814

private def zeroChart {G : Type} [Group G] {r : G → G → Prop} {w : G → ℕ}
    (hw : Indexing r 0 w) : Chart w where
  c := fun _ _ => 0
  d := fun _ => 1
  one := fun _ => rfl
  dc := fun x => ((hw.zero x).mp (Nat.eq_zero_of_le_zero (hw.bounded x))).symm
  cd := by
    intro z i
    have inactive : ¬ Active w i := by
      rintro ⟨ne, x, rfl⟩
      exact ne (Nat.eq_zero_of_le_zero (hw.bounded x))
    rw [ite_eq_right inactive]
  above := fun _ _ _ => rfl
  lead := fun x hx => (hx ((hw.zero x).mp (Nat.eq_zero_of_le_zero (hw.bounded x)))).elim
  sum := fun _ _ _ _ => (add_zero _).symm
  corr := by
    intro X J v x y i _ _
    simp only [Int.cast_zero, sub_self]
    exact Pol.const _

/-- A gap in the numbering can be skipped. At an occupied top level, split
off a cyclic quotient and apply the induction hypothesis to its kernel. -/
theorem hall (it : IterateLaw) {G : Type} [Group G] [Group.FG G] (h : LN G)
    {r : G → G → Prop} (s : ISeries r) {n : ℕ} {w : G → ℕ} (hw : Indexing r n w) :
    Nonempty (Chart w) := by
  induction n generalizing G with
  | zero => exact ⟨zeroChart hw⟩
  | succ n ih =>
    by_cases high : ∃ x, w x = n+1
    · obtain ⟨f, t, lift, ker⟩ := peel h s hw high
      let D : HallSplit w n := ⟨f, t, lift, ker⟩
      have : Group.IsNilpotent G :=
        h.nilpotent_of_injective (MonoidHom.id G) Function.injective_id inferInstance
      let : Group.FG D.K := nil_fg D.K
      obtain ⟨C⟩ := ih (h.of_injective D.K.subtype D.K.subtype_injective)
        (s.pull D.K.subtype D.K.subtype_injective) (D.indexing hw)
      exact ⟨D.extend C it s hw⟩
    · have bound (x : G) : w x ≤ n :=
        Nat.le_of_lt_succ (lt_of_le_of_ne (hw.bounded x) (fun hx => high ⟨x, hx⟩))
      exact ih h s (show Indexing r n w from ⟨hw.level, bound, hw.zero⟩)

end K814

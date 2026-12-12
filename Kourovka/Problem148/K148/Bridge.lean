import K148.Hopf
import K148.Germs

namespace K148

/-- Equality in the quotient means equality on a common open right ray. -/
theorem germ_eq_iff (b c : ℝ ≃o ℝ) :
    germ b = germ c ↔ ∃ a : ℝ, ∀ t : ℝ, a < t → b t = c t := by
  change (b : GermGroup) = (c : GermGroup) ↔ _
  rw [QuotientGroup.eq]
  change (∃ a : ℝ, ∀ t : ℝ, a < t → b.symm (c t) = t) ↔ _
  refine exists_congr fun _ => forall_congr' fun _ => imp_congr_right fun _ => ?_
  exact b.symm_apply_eq.trans eq_comm

private theorem germ_range (b : ℝ ≃o ℝ) :
    (germ.comp (line b)).range = Subgroup.closure ({germ T, germ b} : Set GermGroup) := by
  have hs : Set.range (fun i : Bool => if i then b else T) = {T, b} := by
    rw [Set.range_ite_const (p := fun i : Bool => i = true)
      ⟨true, rfl⟩ ⟨false, by simp⟩, Set.pair_comm]
  rw [← MonoidHom.map_range, line, FreeGroup.range_lift_eq_closure, hs,
    MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]

/-- Abstract freeness implies that the given two generators are a basis,
by applying Hopficity after any isomorphism from their subgroup. -/
private theorem freePair_iff_injective (b : ℝ ≃o ℝ) :
    FreePair b ↔ Function.Injective (germ.comp (line b)) := by
  rw [FreePair, ← germ_range b]
  let φ := germ.comp (line b)
  change Nonempty (φ.range ≃* F) ↔ Function.Injective φ
  constructor
  · rintro ⟨e⟩
    have hi := hopf (e.toMonoidHom.comp φ.rangeRestrict)
      (e.surjective.comp φ.rangeRestrict_surjective)
    apply MonoidHom.rangeRestrict_injective_iff.mp
    intro x y h
    exact hi (congrArg e h)
  · intro hi
    exact ⟨(MonoidHom.ofInjective hi).symm⟩

/-- The two germs generate an abstract free group of rank two precisely when
every nontrivial word, at every finite length bound, moves a point on each ray. -/
theorem freePair_iff_moves (b : ℝ ≃o ℝ) :
    FreePair b ↔ ∀ (a : ℝ) (n : ℕ), 0 < n → Moves b a n := by
  have hker (w : F) : (germ.comp (line b)) w = 1 ↔
      ∃ a : ℝ, ∀ t : ℝ, a < t → line b w t = t := by
    rw [MonoidHom.comp_apply, ← map_one germ, germ_eq_iff]
    exact Iff.rfl
  rw [freePair_iff_injective, injective_iff_map_eq_one]
  constructor
  · intro hk a n _ w hw _
    by_contra! h
    exact hw (hk w ((hker w).mpr ⟨a, h⟩))
  · intro hm w hw
    by_contra h
    obtain ⟨a, ha⟩ := (hker w).mp hw
    obtain ⟨t, ht, hne⟩ :=
      hm a (FreeGroup.norm w + 1) (Nat.succ_pos _) w h (Nat.lt_succ_self _)
    exact hne (ha t ht)

end K148

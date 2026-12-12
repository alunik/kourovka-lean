import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.Pi.Lemmas

/-! The derived length of a group whose commutator subgroup contains a copy of
`G` and embeds in a direct power of `G`. -/

namespace Embedding1873

variable {G H I : Type*} [Group G] [Group H]

/-- Viewed in the original group, the derived series of its commutator subgroup
is the original series shifted by one place. -/
private theorem map_derivedSeries_commutator (H : Type*) [Group H] (n : ℕ) :
    (Subgroup.derivedSeries (commutator H) n).map (commutator H).subtype =
      Subgroup.derivedSeries H (n + 1) := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype,
      Subgroup.derivedSeries_one]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ (commutator H) n, Subgroup.map_commutator, ih,
      Subgroup.derivedSeries_succ H (n + 1)]

/-- The direct power bounds the derived length of the commutator subgroup above,
while the embedded copy of `G` gives the matching lower bound. -/
theorem derivedLength_transfer
    (e : G →* H) (he : Function.Injective e) (her : e.range ≤ commutator H)
    (f : commutator H →* (I → G)) (hf : Function.Injective f)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (ht : Subgroup.derivedSeries G ℓ = ⊥)
    (hn : Subgroup.derivedSeries G (ℓ - 1) ≠ ⊥) :
    Subgroup.derivedSeries H (ℓ + 1) = ⊥ ∧ Subgroup.derivedSeries H ℓ ≠ ⊥ := by
  constructor
  · have htop : Subgroup.derivedSeries (commutator H) ℓ = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      apply Subgroup.mem_bot.mpr
      apply hf
      rw [map_one]
      funext i
      let p := (Pi.evalMonoidHom (fun _ : I => G) i).comp f
      have hxi := Subgroup.map_derivedSeries_le_derivedSeries p ℓ
        (Subgroup.mem_map_of_mem p hx)
      rw [ht] at hxi
      exact Subgroup.mem_bot.mp hxi
    rw [← map_derivedSeries_commutator H ℓ, htop, Subgroup.map_bot]
  · have hmap (n : ℕ) :
        (Subgroup.derivedSeries G n).map e ≤ Subgroup.derivedSeries H (n + 1) := by
      induction n with
      | zero =>
        rw [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.derivedSeries_one]
        exact her
      | succ n ih =>
        rw [Subgroup.derivedSeries_succ G n, Subgroup.map_commutator,
          Subgroup.derivedSeries_succ H (n + 1)]
        exact Subgroup.commutator_mono ih ih
    intro hbot
    have hs := hmap (ℓ - 1)
    rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hℓ), hbot] at hs
    exact hn (((Subgroup.derivedSeries G (ℓ - 1)).map_eq_bot_iff_of_injective he).mp
      (le_bot_iff.mp hs))

end Embedding1873

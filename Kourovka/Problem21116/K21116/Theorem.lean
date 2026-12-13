import K21116.Labels
import K21116.Brooks
import K21116.Separation
import K21116.Branch
import K21116.Average

/-! The negative answer to the unrestricted question printed in Kourovka 21.116.
The finitely generated variation in the manuscript is a separate argument. -/
namespace K21116
noncomputable section

private theorem detect {G : Type} [Group G] (d : F →* G) (Q : G → ℝ)
    (defect : ∀ g h, |Q (g * h) - Q g - Q h| ≤ 3)
    (agree : ∀ a, Q (d a) = Brooks.raw a) : NonzeroH2 G := by
  refine ⟨fun g h => Q g + Q h - Q (g*h), ⟨3, ?_⟩, ?_, ?_⟩
  · intro g h
    dsimp only
    rw [show Q g + Q h - Q (g*h) = -(Q (g*h) - Q g - Q h) by ring, abs_neg]
    exact defect g h
  · intro g h k
    dsimp only
    rw [mul_assoc]
    ring
  · rintro ⟨b, ⟨C, hb⟩, hc⟩
    let f : G → ℝ := fun g => Q g - b g
    have hm (g h : G) : f (g*h) = f g + f h := by
      unfold f
      linarith only [hc g h]
    have h1 : f 1 = 0 := by
      have hu := hm 1 1
      rw [one_mul] at hu
      linarith
    have hi (g : G) : f g⁻¹ = -f g := by
      have hu := hm g g⁻¹
      rw [mul_inv_cancel, h1] at hu
      linarith
    have hz : f (d Brooks.comm) = 0 := by
      unfold Brooks.comm
      simp only [map_mul, map_inv, hm, hi]
      ring
    have hp (n : ℕ) : f (d (Brooks.comm ^ n)) = 0 := by
      induction n with
      | zero => rw [pow_zero, map_one, h1]
      | succ n ih => rw [pow_succ, map_mul, hm, ih, hz, zero_add]
    obtain ⟨n,hn⟩ := exists_nat_gt C
    have hv := hp n
    unfold f at hv
    rw [agree, Brooks.powers] at hv
    exact (not_le.mpr hn) ((sub_eq_zero.mp hv).le.trans
      ((le_abs_self _).trans (hb _)))

theorem tree_nonzero {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (ρ : Action X) (hs : Separates ρ) : NonzeroH2 (treeGroup ρ) := by
  obtain ⟨A, hconst, hav⟩ := averaging X
  let score (g : treeGroup ρ) := fun x => Brooks.raw (label ρ g x)
  have loc (g : treeGroup ρ) : Local (score g) := label_local ρ hs g Brooks.raw
  apply detect (diag ρ) (fun g => A (score g))
  · intro g h
    apply hav _ _ _ (loc g) (loc h) (loc (g*h)) h.val ((group_spec ρ _).mp h.property).1
    intro x
    unfold score
    rw [label_mul ρ hs]
    exact Brooks.defect _ _
  · intro a
    have he : score (diag ρ a) = fun _ => Brooks.raw a :=
      funext fun x => congrArg Brooks.raw (label_diag ρ hs a x)
    rw [he, hconst]

/-- A branch group with nonvanishing bounded cohomology in degree two. -/
theorem kourovka_21_116 :
    ∃ (X : ℕ → Type) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Nontrivial (X i))
      (G : Subgroup (Perm X)), Branch G ∧ NonzeroH2 G := by
  obtain ⟨X, hfin, hnt, ρ, hs⟩ := separation
  let : ∀ i, Fintype (X i) := hfin
  let : ∀ i, Nontrivial (X i) := hnt
  exact ⟨X, hfin, hnt, treeGroup ρ, branch ρ _ (group_spec ρ), tree_nonzero ρ hs⟩

end
end K21116

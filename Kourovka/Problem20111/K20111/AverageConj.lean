import K20111.AverageShear
import K20111.Basic
import K20111.Symbols

/-! Realizing a finite sum of substituted displacements by a product of conjugates. -/

noncomputable section
namespace K20111.Average
open MvPowerSeries Finset

variable {N : Subgroup G} {m h l : ℕ} {g : G}

/-- A cube changes only in order at least 3(h-1) under a substitution
of level h, which suffices for the product estimate. -/
private lemma cube_error (a : G) (ha : level h a) (hh : 2 ≤ h) (r : R) :
    O (h+h-1) (r^3 - subst a.val (r^3)) := by
  rw [subst_pow a.hasSubst, ← cube_sub]
  have H := ((O.any r).subst_disp ha hh).neg
  rw [neg_sub] at H
  exact (H.pow 3).mono (by omega)

/-- Use t a = g t, so the only error is the change in the displacement
of the shear t under substitution by a. -/
private lemma shear_conj (i : Bool) (hm : 2 ≤ m) (hn : NormalIn N m) (hg : g ∈ N)
    (hh : 2 ≤ h) (hl : level h g) (u : Idx l) :
    ∃ a ∈ N, level h a ∧
      Deep (h+h-1) (disp a - fun j => subst (shear i hm u).val (disp g j)) := by
  let t := shear i hm u
  let a := t⁻¹*g*t
  have tm : level m t := by
    unfold level t shear
    rw [disp_make]
    exact deep_vec _ (step_deep _ _ _)
  have hN : a ∈ N := by simpa [a] using hn t⁻¹ (tm.inv hm) g hg
  have ha : level h a := by simpa [a] using hl.conj t⁻¹ hh
  refine ⟨a, hN, ha, ?_⟩
  intro j
  have c : ∃ r : R, disp t j = r^3 := by
    simp only [t, shear, disp_make, vec]
    split
    · exact ⟨seed i m u, rfl⟩
    · exact ⟨0, by simp⟩
  obtain ⟨r,hr⟩ := c
  have E := cube_error a ha hh r
  rw [← hr] at E
  have eq : t*a = g*t := by simp [a, ← mul_assoc]
  change O (h+h-1) (disp a j - subst t.val (disp g j))
  simp only [disp, Pi.sub_apply, subst_sub a.hasSubst, subst_X a.hasSubst] at E
  rw [← G.mul_apply, eq, G.mul_apply] at E
  simp only [disp, Pi.sub_apply, subst_sub t.hasSubst, subst_X t.hasSubst]
  convert E using 1
  ring

/-- Assemble the average inside the abstract subgroup, retaining the
precision needed for all the moments to cancel. -/
theorem avg_N (i : Bool) (hm : 2 ≤ m) (l : ℕ) (hn : NormalIn N m) (hg : g ∈ N)
    (hh : 2 ≤ h) (hl : level h g) :
    ∃ a ∈ N, Deep (h+h-1) (disp a - fun j => avg i hm l (disp g j)) := by
  have aux (s : Finset (Idx l)) :
      ∃ a ∈ N, level h a ∧
        Deep (h+h-1) (disp a - fun j => ∑ u ∈ s, subst (shear i hm u).val (disp g j)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, N.one_mem, level.one _, ?_⟩
      intro j
      rw [Pi.sub_apply, sum_empty, sub_zero]
      exact level.one _ j
    | @insert u s hu ih =>
      obtain ⟨a, ha, la, ea⟩ := shear_conj i hm hn hg hh hl u
      obtain ⟨b, hb, lb, eb⟩ := ih
      refine ⟨a*b, N.mul_mem ha hb, la.mul lb hh, ?_⟩
      intro j
      have E := (la j).subst_disp lb hh
      have A := ea j
      have B := eb j
      simp only [Pi.sub_apply, disp, subst_sub b.hasSubst, subst_X b.hasSubst] at E A B
      simp only [Pi.sub_apply, disp, G.mul_apply, sum_insert hu]
      convert (E.add A).add B using 1
      ring
  obtain ⟨a,ha,_,e⟩ := aux univ
  exact ⟨a,ha,e⟩

end K20111.Average

import K739.Dimension
import K739.Free
import K739.Orbit
import K739.Redundant
import K739.Regular
import K739.Relations

noncomputable section
open Module Equiv
namespace K739

private def translate {X : Type} (g : Perm X) : V X →ₗ[ℚ] V X where
  toFun := act g
  map_add' := act_add g
  map_smul' := by intros; rfl

private theorem preimage_norm {X : Type} (a : Perm X) (z : V X)
    (h : act a z = z) (p : ℕ) (hp : 0 < p) :
    ∃ w, normOp a p w = z := by
  have hv (i : ℕ) : act (a ^ i) z = z := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, act_mul, h, ih]
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨(p : ℚ)⁻¹ • z, ?_⟩
  rw [map_smul, normOp_apply]
  simp only [hv, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hq]

private theorem too_few_principals {p : ℕ} (hp : 7 ≤ p)
    {X : Type} [Fintype X] [Nonempty X] (q : Pres p 1 2 →* Perm X)
    (ha : FreeOrder (q (PresentedGroup.of false)) p)
    (hb : FreeOrder (q (PresentedGroup.of true)) 2)
    (hr : FreeOrder (q (PresentedGroup.of false) * q (PresentedGroup.of true)) 3)
    (H : AllPrincipal q) : False := by
  let a := q (PresentedGroup.of false)
  let b := q (PresentedGroup.of true)
  let r := a * b
  have hp' : 0 < p := by omega
  have had := norm_rank a p hp' ha.1 ha.2
  have hbd := norm_rank b 2 (by decide) hb.1 hb.2
  have hrd := norm_rank r 3 (by decide) hr.1 hr.2
  refine dim_contra hp (finrank_pos : 0 < finrank ℚ (V X)) hbd hrd had ?_
  let d := LinearMap.id (R := ℚ) (M := V X) - translate b
  have hdim : finrank ℚ (LinearMap.range ((normOp r 3).comp (translate a))) ≤
      finrank ℚ (LinearMap.range (normOp r 3)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  refine le_trans (dim_bound (normOp b 2) ((normOp r 3).comp (translate a)) d (normOp a p) ?_)
    (Nat.add_le_add_right (Nat.add_le_add_left hdim _) _)
  intro y hy hry
  have h1 : y + act b y = 0 := by
    simpa [normOp_apply, Finset.sum_range_succ] using hy
  have h2 : act a y + act r (act a y) + act (r ^ 2) (act a y) = 0 := by
    change normOp r 3 (act a y) = 0 at hry
    simpa [normOp_apply, Finset.sum_range_succ] using hry
  obtain ⟨c,hc,hca,hcb⟩ := (rows_iff q y).mp (redundant a b hb.1 hr.1 y h1 h2)
  obtain ⟨z,hz⟩ := H c hc
  have hfix : act a z = z :=
    (sub_eq_zero.mp ((hz (PresentedGroup.of false)).symm.trans hca)).symm
  obtain ⟨w,hw⟩ := preimage_norm a z hfix p hp'
  refine ⟨w, ?_⟩
  rw [hw]
  exact hcb.symm.trans (hz (PresentedGroup.of true))

private theorem exception_aux {p s t : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (hs : s = 1) (ht : t = 2)
    (q : Pres p s t →* Perm (Pt p))
    (ha : q (PresentedGroup.of false) = A p) (hb : q (PresentedGroup.of true) = B p) :
    ¬ Finite (Abelianization q.ker) := by
  subst s
  subst t
  classical
  intro h
  rw [← ker_leftReg q] at h
  obtain ⟨hf,hg,hk⟩ := free_generators q ha hb
  exact too_few_principals hp (leftReg q) hf hg hk (finite_principal _ h)

/-- The allowed parameter 1 rules out every prime from 7 onwards. -/
theorem exceptional_one {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ¬ Finite (Abelianization (quotientMap (1 : ZMod p) one_ne_zero).ker) := by
  refine exception_aux hp ?_ ?_ _ (quotientMap_a _ _) (quotientMap_b _ _)
  · exact ZMod.val_one p
  · rw [div_one]
    exact ZMod.val_natCast_of_lt (by omega : 2 < p)

end K739

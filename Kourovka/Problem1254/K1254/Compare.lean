import K1254.Probe
import K1254.Pure
import K1254.Analysis

/-! Comparisons on pure shifts and their interpretation in a putative realization. -/

noncomputable section
namespace K1254
open Classical
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
variable {Φ : CSub (Gr Idx) ≃o CSub A} {x y : A}

def line (i j : Idx) (r s : ℝ) := pair i j (R r) (R s)

theorem line_f (i j : Idx) (r s : ℝ) (l : Idx) (t : ℝ) :
    (line i j r s l).f t = 0 := by
  unfold line pair
  split_ifs <;> simp

theorem line_cont (i j : Idx) (l : Idx) :
    Continuous fun v : ℝ × ℝ => (line i j v.1 v.2 l).r := by
  by_cases hi : l = i
  · simpa [line, pair, hi] using (continuous_fst : Continuous (@Prod.fst ℝ ℝ))
  by_cases hj : l = j
  · subst l
    simpa [line, pair, hi] using (continuous_snd : Continuous (@Prod.snd ℝ ℝ))
  simp [line, pair, hi, hj, continuous_const]

theorem line_hom (i j : Idx) (r s c : ℝ) (l : Idx) :
    (line i j (c*r) (c*s) l).r = c * (line i j r s l).r := by
  unfold line pair
  split_ifs <;> simp

namespace Probe

variable (d : Probe Φ x y)
def F (i j : Idx) (r s : ℝ) : ℝ :=
  (d.pos.eval (line i j r s)).r - (d.neg.eval (line i j r s)).r

def tied (w : Idx → W) : Prop := Fix (d.pos.eval w) ∧ Fix (d.neg.eval w)

theorem tie (w : Idx → W) : d.tied w ↔ x - y ∈ (Φ (stab w)).1 := by
  rw [tied, d.pos_mem, d.neg_mem, diff_mem]

omit [IsOrderedAddMonoid A]

theorem min_zero (w : Idx → W) :
    (d.pos.eval w).r ⊓ (d.neg.eval w).r = 0 :=
  congrArg W.r (d.disj w)

theorem F_tie (i j : Idx) (r s : ℝ) :
    d.F i j r s = 0 ↔ d.tied (line i j r s) := by
  have h := d.min_zero (line i j r s)
  rw [F, sub_eq_zero, tied, Fix, Fix, d.pos.pure _ (line_f i j r s),
    d.neg.pure _ (line_f i j r s)]
  constructor
  · intro e
    rw [e, inf_idem] at h
    exact ⟨⟨e.trans h,rfl⟩,h,rfl⟩
  · exact fun u => u.1.1.trans u.2.1.symm

theorem F_pos (i j : Idx) (r s : ℝ) :
    0 < d.F i j r s ↔ (x - y) ⊔ 0 ∉ (Φ (stab (line i j r s))).1 := by
  let w := line i j r s
  rw [F, sub_pos, ← d.pos_mem, Fix, d.pos.pure _ (line_f i j r s)]
  have nn : 0 ≤ (d.neg.eval w).r := W.r_le (d.neg_nn w)
  refine ⟨fun h he => (nn.trans_lt h).ne he.1.symm, ?_⟩
  intro h
  by_contra! hn
  have e := d.min_zero w
  rw [inf_of_le_left hn] at e
  exact h ⟨e,rfl⟩

theorem F_neg (i j : Idx) (r s : ℝ) :
    d.F i j r s < 0 ↔ (y - x) ⊔ 0 ∉ (Φ (stab (line i j r s))).1 := by
  let w := line i j r s
  rw [F, sub_neg, ← d.neg_mem, Fix, d.neg.pure _ (line_f i j r s)]
  have nn : 0 ≤ (d.pos.eval w).r := W.r_le (d.pos_nn w)
  refine ⟨fun h he => (nn.trans_lt h).ne he.1.symm, ?_⟩
  intro h
  by_contra! hn
  have e := d.min_zero w
  rw [inf_of_le_right hn] at e
  exact h ⟨e,rfl⟩

theorem good (i j : Idx) (hp : 0 < d.F i j 1 0) (hn : d.F i j 0 1 < 0) :
    Good (d.F i j) where
  cont := (d.pos.cont (fun v => line i j v.1 v.2) (line_cont i j)).sub
    (d.neg.cont (fun v => line i j v.1 v.2) (line_cont i j))
  hom c hc r s := by
    rw [F, F, d.pos.hom _ _ c hc (line_hom i j r s c),
      d.neg.hom _ _ c hc (line_hom i j r s c), mul_sub]
  pos := hp
  neg := hn

end Probe
end K1254

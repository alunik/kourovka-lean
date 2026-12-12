import Obstruction.Base

noncomputable section
open Filter Topology
namespace K108

theorem continuous_operator : Continuous (fun u : K => (u : V → V)) :=
  continuous_induced_dom

theorem continuous_at_vector (v : V) : Continuous (fun u : K => u v) :=
  (continuous_apply v).comp continuous_operator

instance : T2Space K :=
  T2Space.of_injective_continuous (fun _ _ h => LinearIsometryEquiv.ext (congrFun h))
    continuous_operator

/-- Strong convergence gives joint continuity because the operators are isometries. -/
theorem continuous_act : Continuous (fun p : K × V => p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun q : K × V => dist q.2 p.2) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (continuous_snd.tendsto p)
  have h₂ : Tendsto (fun q : K × V => dist (q.1 p.2) (p.1 p.2)) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (((continuous_at_vector p.2).comp continuous_fst).tendsto p)
  have hu := h₁.add h₂
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => dist_nonneg) (fun q => ?_)
  exact (dist_triangle (q.1 q.2) (q.1 p.2) (p.1 p.2)).trans_eq
    (congrArg (· + dist (q.1 p.2) (p.1 p.2)) (q.1.isometry.dist_eq q.2 p.2))

instance : IsTopologicalGroup K where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro v
    exact continuous_act.comp (continuous_fst.prodMk ((continuous_at_vector v).comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro v
    change Continuous (fun u : K => u.symm v)
    rw [continuous_iff_continuousAt]
    intro u
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := tendsto_iff_dist_tendsto_zero.mp ((continuous_at_vector (u.symm v)).tendsto u)
    refine h.congr' (Eventually.of_forall fun w => ?_)
    change dist (w (u.symm v)) (u (u.symm v)) = dist (w.symm v) (u.symm v)
    rw [← w.isometry.dist_eq (w.symm v) (u.symm v), w.apply_symm_apply, u.apply_symm_apply,
      dist_comm]

end K108

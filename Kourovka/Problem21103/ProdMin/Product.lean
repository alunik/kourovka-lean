import ProdMin.FactorDefs
import Mathlib.Topology.Constructions

/-!
# A weaker Hausdorff topology on the product

The product acts on two kinds of discrete sets. On the first it acts by
permuting the positions of the binary cube and translating the bit at each
position. The second action uses left and right multiplication by adjacent
levels of the tower. We use the topology of pointwise convergence of the
combined action.
-/

noncomputable section

namespace ProdMin

open Filter Topology

private theorem eventually_eval_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] {f : A → B} (hf : Continuous f) (a : A) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  have h := hf.continuousAt (x := a)
  rwa [ContinuousAt, nhds_discrete B, tendsto_pure] at h

/-- Pointwise convergence for a permutation action is a group topology. -/
private theorem action_group {G X : Type} [Group G] [TopologicalSpace X]
    [DiscreteTopology X] (ρ : G → X → X)
    (one : ∀ t, ρ 1 t = t)
    (mul : ∀ g h t, ρ (g * h) t = ρ g (ρ h t)) :
    @IsTopologicalGroup G (TopologicalSpace.induced ρ inferInstance) _ := by
  let _ : TopologicalSpace G := TopologicalSpace.induced ρ inferInstance
  have ev (t : X) : Continuous (fun g => ρ g t) :=
    (continuous_apply t).comp continuous_induced_dom
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    refine continuous_pi fun t => continuous_iff_continuousAt.mpr fun p => ?_
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_eval_eq ((ev t).comp continuous_snd) p,
      eventually_eval_eq ((ev (ρ p.2 t)).comp continuous_fst) p] with q hs hf
    change ρ q.2 t = ρ p.2 t at hs
    change ρ (q.1 * q.2) t = ρ (p.1 * p.2) t
    rw [mul, mul, hs]
    exact hf
  · apply continuous_induced_rng.mpr
    refine continuous_pi fun t => continuous_iff_continuousAt.mpr fun p => ?_
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_eval_eq (ev (ρ p⁻¹ t)) p] with q h
    change ρ q⁻¹ t = ρ p⁻¹ t
    have eq : ρ q (ρ p⁻¹ t) = t := h.trans (by rw [← mul, mul_inv_cancel, one])
    calc
      ρ q⁻¹ t = ρ q⁻¹ (ρ q (ρ p⁻¹ t)) := congrArg (ρ q⁻¹) eq.symm
      _ = ρ p⁻¹ t := by rw [← mul, inv_mul_cancel, one]

/-- A faithful action with open stabilizers witnesses nonminimality if a net
fixes every point eventually but does not tend to the identity. -/
private theorem not_minimal_of_action {G X I : Type} [Group G] [t : TopologicalSpace G]
    (ρ : G → X → X)
    (one : ∀ x, ρ 1 x = x)
    (mul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (faithful : ∀ g, (∀ x, ρ g x = x) → g = 1)
    (loc : ∀ g x, ∀ᶠ h in 𝓝 g, ρ h x = ρ g x)
    (l : Filter I) (f : I → G)
    (fix : ∀ x, ∀ᶠ i in l, ρ (f i) x = x)
    (bad : ¬ Tendsto f l (𝓝 1)) : ¬ Minimal G := by
  let _ : TopologicalSpace X := ⊥
  let _ : DiscreteTopology X := ⟨rfl⟩
  have cont : Continuous ρ :=
    continuous_pi fun x => continuous_iff_continuousAt.mpr fun g =>
      tendsto_nhds_of_eventually_eq (loc g x)
  let s := TopologicalSpace.induced ρ inferInstance
  have inj : Function.Injective ρ := by
    intro g h eq
    apply inv_mul_eq_one.mp
    apply faithful
    intro x
    rw [mul, ← eq, ← mul, inv_mul_cancel, one]
  have sep : @T2Space G s := by
    let _ : TopologicalSpace G := s
    exact T2Space.of_injective_continuous inj continuous_induced_dom
  intro hmin
  have eq : s = t :=
    hmin s (continuous_iff_le_induced.mp cont) sep (action_group ρ one mul)
  apply bad
  rw [← eq]
  unfold s
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro x
  apply tendsto_nhds_of_eventually_eq
  rw [one]
  exact fix x

end ProdMin

namespace ProdMin.Tower

open Filter Topology

variable (D : Tower)

/-- Two sorts of test points for the product. -/
private inductive Test (D : Tower) where
  | cube (n : ℕ) (t : D.T n) (b : Bit)
  | link (n : ℕ) (a : D.N n)

/-- The standard wreath action at individual levels together with the
left-right action across each pair of adjacent levels. -/
private def observe (g : ∀ n, D.G n) : Test D → Test D
  | .cube n t b =>
      .cube n (D.p n (g n).right t) ((g n).left (D.p n (g n).right t) * b)
  | .link n a =>
      .link n ((g n).right * a * (D.h n (g (n+1)).right)⁻¹)

private theorem observe_one (t : Test D) : observe D 1 t = t := by
  cases t <;> simp [observe]

private theorem observe_mul (g h : ∀ n, D.G n) (t : Test D) :
    observe D (g * h) t = observe D g (observe D h t) := by
  cases t <;> simp [observe, mul_assoc]

private theorem observe_faithful (g : ∀ n, D.G n)
    (fix : ∀ x, observe D g x = x) : g = 1 := by
  have base (n : ℕ) (t : D.T n) :
      D.p n (g n).right t = t ∧ (g n).left (D.p n (g n).right t) = 1 := by
    simpa [observe] using fix (.cube n t 1)
  have right (n : ℕ) : (g n).right = 1 := by
    have h := D.kill n (g (n+1)).right (fun t => (base (n+1) t).1)
    simpa [observe, h] using fix (.link n 1)
  funext n
  apply SemidirectProduct.ext
  · funext t
    have eq := (base n t).2
    rw [(base n t).1] at eq
    exact eq
  · exact right n

private theorem observe_locally_constant (g : ∀ n, D.G n) (x : Test D) :
    ∀ᶠ h in 𝓝 g, observe D h x = observe D g x := by
  have r (n : ℕ) : ∀ᶠ h in 𝓝 g, (h n).right = (g n).right :=
    eventually_eval_eq ((D.continuous_right n).comp (continuous_apply n)) g
  have f (n : ℕ) (t : D.T n) : ∀ᶠ h in 𝓝 g, (h n).left t = (g n).left t :=
    eventually_eval_eq ((continuous_apply t).comp
      ((D.continuous_left n).comp (continuous_apply n))) g
  cases x with
  | cube n t b =>
      filter_upwards [r n, f n (D.p n (g n).right t)] with h hr hf
      simp only [observe, hr, hf]
  | link n a =>
      filter_upwards [r n, r (n+1)] with h hr hs
      simp only [observe, hr, hs]

private def diagonal (i : D.I) : ∀ n, D.G n := fun n => ⟨1, D.x n i⟩

private theorem diagonal_fixes (t : Test D) :
    ∀ᶠ i in D.l, observe D (diagonal D i) t = t := by
  cases t with
  | cube n t b =>
      filter_upwards [D.fixT n t] with i hi
      simp [observe, diagonal, hi]
  | link n a =>
      filter_upwards [D.fixN n a] with i hi
      simp [observe, diagonal, D.bond, hi, mul_assoc]

private theorem diagonal_not_tendsto : ¬ Tendsto (diagonal D) D.l (𝓝 1) := by
  intro ht
  have h : Tendsto (fun i => D.x 0 i) D.l (𝓝 1) :=
    (((D.continuous_right 0).comp (continuous_apply 0)).tendsto 1).comp ht
  rw [nhds_discrete, tendsto_pure] at h
  let _ := D.ne
  obtain ⟨i, hi⟩ := h.exists
  exact D.xne i hi

/-- The coordinatewise product of the tower factors admits a strictly
coarser Hausdorff group topology. -/
theorem product_not_minimal : ¬ Minimal (∀ n, D.G n) :=
  not_minimal_of_action (observe D) (observe_one D) (observe_mul D)
    (observe_faithful D) (observe_locally_constant D) D.l (diagonal D)
    (diagonal_fixes D) (diagonal_not_tendsto D)

end ProdMin.Tower

import Mathlib

/-!
Generic perturbation of paths of increasing real permutations.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology Polynomial
namespace K1252.Path

section Interpolation

variable {E : Type} [DecidableEq E]

def interp (s : Finset E) (u y : E → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, y i * ∏ j ∈ s.erase i, ((u i - u j)⁻¹ * (z - u j))

theorem interp_eq (s : Finset E) (u y : E → ℝ) (z : ℝ) :
    interp s u y z = eval z (Lagrange.interpolate s u y) := by
  simp only [interp, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub, eval_X]

theorem interp_recover {s : Finset E} {u v y c : E → ℝ}
    (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s)
    (h : ∀ i ∈ s, interp s u c (v i) = y i) {j : E} (hj : j ∈ s) :
    interp s v y (u j) = c j := by
  have he : Lagrange.interpolate s u c = Lagrange.interpolate s v y := by
    apply Lagrange.eq_interpolate_of_eval_eq y hv (Lagrange.degree_interpolate_lt c hu)
    simpa only [interp_eq] using h
  rw [interp_eq, ← he]
  exact Lagrange.eval_interpolate_at_node c hu hj

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem diffProd {D : Set X} (s : Finset E) (A : E → X → ℝ)
    (hA : ∀ i ∈ s, DifferentiableOn ℝ (A i) D) :
    DifferentiableOn ℝ (fun x => ∏ i ∈ s, A i x) D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hA a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem interp_diff {D : Set X} {s : Finset E} {u y : X → E → ℝ} (z : ℝ)
    (hu : ∀ i, DifferentiableOn ℝ (fun x => u x i) D)
    (hy : ∀ i, DifferentiableOn ℝ (fun x => y x i) D)
    (hi : ∀ x ∈ D, Set.InjOn (u x) ↑s) :
    DifferentiableOn ℝ (fun x => interp s (u x) (y x) z) D := by
  unfold interp
  refine DifferentiableOn.fun_sum (fun i h => (hy i).mul ?_)
  refine diffProd (s.erase i) (fun j x => (u x i - u x j)⁻¹ * (z - u x j)) ?_
  intro j hj
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
  refine DifferentiableOn.mul (((hu i).sub (hu j)).inv ?_) ((differentiableOn_const z).sub (hu j))
  intro x hx
  exact sub_ne_zero.mpr (fun e => hne (hi x hx hm h e.symm))

end Interpolation

section Graph

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq ι]

def nodes (src : E → V) (z : ℝ → ℝ) (p : (V → ℝ) × ℝ) (e : E) : ℝ := z (p.1 (src e))

def dates (src dst : E → V) (lab : E → ι) (d : ι → ℝ → ℝ)
    (p : (V → ℝ) × ℝ) (e : E) : ℝ := (p.1 (dst e) - p.1 (src e)) / p.2 - d (lab e) (p.1 (src e))

def block (lab : E → ι) (i : ι) : Finset E := Finset.univ.filter (fun e => lab e = i)

def badCoeffs (src dst : E → V) (lab : E → ι) (d : ι → ℝ → ℝ) (z : ℝ → ℝ)
    (u : E → ℝ) (p : (V → ℝ) × ℝ) (e : E) : ℝ :=
  interp (block lab (lab e)) (nodes src z p) (dates src dst lab d p) (u e)

def chart (V : Type) : Set ((V → ℝ) × ℝ) :=
  {p | Function.Injective p.1 ∧ p.2 ≠ 0}

omit [Fintype V] [DecidableEq E] in
theorem inj_nodes {src : E → V} {lab : E → ι} {z : ℝ → ℝ}
    (fold : Function.Injective (fun e => (lab e, src e))) (hz : Function.Injective z)
    (i : ι) {p : (V → ℝ) × ℝ} (hp : p ∈ chart V) :
    Set.InjOn (nodes src z p) ↑(block lab i) := by
  intro a ha b hb he
  apply fold
  have h₁ : lab a = i := (Finset.mem_filter.mp ha).2
  have h₂ : lab b = i := (Finset.mem_filter.mp hb).2
  exact Prod.ext (h₁.trans h₂.symm) (hp.1 (hz he))

theorem badCoeffs_diff {src : E → V} (dst : E → V) {lab : E → ι} {d : ι → ℝ → ℝ}
    {z : ℝ → ℝ} (u : E → ℝ)
    (fold : Function.Injective (fun e => (lab e, src e))) (hz : Function.Injective z)
    (dz : Differentiable ℝ z) (dd : ∀ i, Differentiable ℝ (d i)) :
    DifferentiableOn ℝ (badCoeffs src dst lab d z u) (chart V) := by
  have hcoord (v : V) : DifferentiableOn ℝ (fun p : (V → ℝ) × ℝ => p.1 v) (chart V) :=
    by fun_prop
  apply differentiableOn_pi.mpr
  intro e
  unfold badCoeffs
  apply interp_diff
  · intro i
    exact dz.comp_differentiableOn (hcoord (src i))
  · intro i
    simp only [dates, div_eq_mul_inv]
    have ht : DifferentiableOn ℝ (fun p : (V → ℝ) × ℝ => p.2) (chart V) := by fun_prop
    exact (((hcoord (dst i)).sub (hcoord (src i))).mul (ht.inv (fun p h => h.2))).sub
      ((dd (lab i)).comp_differentiableOn (hcoord (src i)))
  · exact fun _ hp => inj_nodes fold hz _ hp

theorem dense_avoiding_coefficients {src : E → V} (dst : E → V) {lab : E → ι}
    {d : ι → ℝ → ℝ} {z : ℝ → ℝ} (u : E → ℝ)
    (fold : Function.Injective (fun e => (lab e, src e))) (hz : Function.Injective z)
    (dz : Differentiable ℝ z) (dd : ∀ i, Differentiable ℝ (d i))
    (hrank : Fintype.card V + 1 < Fintype.card E) :
    Dense (badCoeffs src dst lab d z u '' chart V)ᶜ := by
  apply (badCoeffs_diff dst u fold hz dz dd).dense_compl_image_of_dimH_lt_finrank
  apply lt_of_le_of_lt (dimH_mono (subset_univ _))
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_self, Module.finrank_pi]
  exact Nat.cast_lt.mpr hrank

/-- The labelled edges of a finite graph occur in the orbit at parameter p.2. -/
def Realized (src dst : E → V) (lab : E → ι) (d : ι → ℝ → ℝ)
    (p : (V → ℝ) × ℝ) : Prop :=
  ∀ e, p.1 (src e) + p.2 * d (lab e) (p.1 (src e)) = p.1 (dst e)

omit [Fintype V] in
theorem realized_forces_coefficients {src dst : E → V} {lab : E → ι}
    {d d' : ι → ℝ → ℝ} {z : ℝ → ℝ} {u c : E → ℝ}
    (hu : Function.Injective u)
    (fold : Function.Injective (fun e => (lab e, src e))) (hz : Function.Injective z)
    (hd : ∀ i x, d' i x = d i x + interp (block lab i) u c (z x))
    {p : (V → ℝ) × ℝ} (hp : p ∈ chart V)
    (hr : Realized src dst lab d' p) :
    badCoeffs src dst lab d z u p = c := by
  funext e
  apply interp_recover (hu.injOn (s := ↑(block lab (lab e))))
    (inj_nodes fold hz (lab e) hp) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  intro j hj
  have he : lab j = lab e := (Finset.mem_filter.mp hj).2
  specialize hr j
  rw [hd, he] at hr
  unfold nodes dates
  rw [he, eq_sub_iff_add_eq, eq_div_iff hp.2]
  linarith

/-- Space of displacements with enough independent labelwise polynomial perturbations. -/
structure Family (A ι : Type) [TopologicalSpace A] [DecidableEq ι] where
  d : A → ι → ℝ → ℝ
  z : ℝ → ℝ
  inj : Function.Injective z
  dz : Differentiable ℝ z
  dd : ∀ a i, Differentiable ℝ (d a i)
  joint : ∀ i, Continuous (fun q : A × ℝ => d q.1 i q.2)
  vary : ∀ (a : A) {m : ℕ} (l : Fin m → ι) (u : Fin m → ℝ),
    ∃ f : (Fin m → ℝ) → A, ContinuousAt f 0 ∧ f 0 = a ∧
      ∀ c i x, d (f c) i x = d a i x + interp (block l i) u c (z x)
  translate : ∀ (a : A), ∃ f : (ι → ℝ) → A, ContinuousAt f 0 ∧ f 0 = a ∧
      ∀ c i x, d (f c) i x = d a i x + c i

variable {A : Type} [TopologicalSpace A]

theorem Family.dense_graph (F : Family A ι) {m : ℕ}
    {src : Fin m → V} (dst : Fin m → V) {lab : Fin m → ι}
    (fold : Function.Injective (fun e => (lab e, src e)))
    (hrank : Fintype.card V + 1 < m) :
    Dense {a | ∀ p ∈ chart V, ¬ Realized src dst lab (F.d a) p} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨a, ha⟩
  let u : Fin m → ℝ := fun e => (e.val : ℝ)
  have hu : Function.Injective u := by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) h
  obtain ⟨f, hfc, hf0, hf⟩ := F.vary a lab u
  have hden := dense_avoiding_coefficients dst u fold F.inj F.dz (F.dd a)
    (by simpa only [Fintype.card_fin] using hrank)
  obtain ⟨c, hc, hcf⟩ := hden.inter_nhds_nonempty (hfc (hU.mem_nhds (show f 0 ∈ U by rwa [hf0])))
  refine ⟨f c, hcf, ?_⟩
  intro p hp hr
  exact hc ⟨p, hp, realized_forces_coefficients hu fold F.inj (hf c) hp hr⟩

theorem Family.dense_noFix [Fintype ι] (F : Family A ι)
    (hrank : 1 < Fintype.card ι) :
    Dense {a | ∀ x : ℝ, ¬ ∀ i, F.d a i x = 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨a, ha⟩
  let b : ℝ → ι → ℝ := fun x i => - F.d a i x
  have hd : Differentiable ℝ b := differentiable_pi.mpr fun i => (F.dd a i).neg
  have hden : Dense (Set.range b)ᶜ :=
    dense_compl_of_dimH_lt_finrank (hd.dimH_range_le.trans_lt (Nat.cast_lt.mpr (by rwa [Module.finrank_self, Module.finrank_pi])))
  obtain ⟨f, hfc, hf0, hf⟩ := F.translate a
  obtain ⟨c, hc, hcf⟩ := hden.inter_nhds_nonempty (hfc (hU.mem_nhds (show f 0 ∈ U by rwa [hf0])))
  refine ⟨f c, hcf, ?_⟩
  intro x hx
  refine hc ⟨x, ?_⟩
  funext i
  specialize hx i
  rw [hf] at hx
  dsimp [b]
  linarith

theorem chart_open : IsOpen (chart V) := by
  classical
  have he : chart V =
      {p : (V → ℝ) × ℝ | p.2 ≠ 0} ∩
       ⋂ v : V, ⋂ w : V, ⋂ (_ : v ≠ w), {p : (V → ℝ) × ℝ | p.1 v ≠ p.1 w} := by
    ext p
    simp only [chart, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · exact fun ⟨h,k⟩ => ⟨k, fun v w hn he => hn (h he)⟩
    · exact fun ⟨k,h⟩ => ⟨fun v w he => Classical.byContradiction fun hn => h v w hn he, k⟩
  rw [he]
  refine IsOpen.inter (isOpen_ne_fun continuous_snd continuous_const) ?_
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) (by fun_prop)

section Avoid

variable {P : Type} [TopologicalSpace P]

private theorem avoid_open {K : Set P} (hk : IsCompact K) {R : A → P → Prop}
    (hc : IsClosed {q : A × P | R q.1 q.2}) :
    IsOpen {a | ∀ p ∈ K, ¬ R a p} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hs : IsClosed {q : A × K | R q.1 q.2.val} :=
    hc.preimage (show Continuous (fun q : A × K => (q.1,q.2.val)) by fun_prop)
  have he : {a | ∀ p ∈ K, ¬ R a p} = (Prod.fst '' {q : A × K | R q.1 q.2.val})ᶜ := by
    ext a
    constructor
    · rintro h ⟨⟨b,p⟩,hbp,rfl⟩
      exact h p p.property hbp
    · intro h p hp hr
      exact h ⟨(a,⟨p,hp⟩),hr,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hs).isOpen_compl

private theorem avoid_residual {D : Set P} (hD : IsSigmaCompact D)
    {R : A → P → Prop} (hc : IsClosed {q : A × P | R q.1 q.2})
    (hd : Dense {a | ∀ p ∈ D, ¬ R a p}) :
    {a | ∀ p ∈ D, ¬ R a p} ∈ residual A := by
  obtain ⟨K,hK,rfl⟩ := hD
  have hm (n : ℕ) : {a | ∀ p ∈ K n, ¬ R a p} ∈ residual A :=
    residual_of_dense_open (avoid_open (hK n) hc)
      (by
        apply hd.mono
        intro a h p hp
        exact h p (mem_iUnion.mpr ⟨n,hp⟩))
  apply Filter.mem_of_superset (countable_iInter_mem.mpr hm)
  intro a ha p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp
  exact mem_iInter.mp ha n p hn

end Avoid

theorem Family.graph_residual (F : Family A ι) {m : ℕ}
    {src : Fin m → V} (dst : Fin m → V) {lab : Fin m → ι}
    (fold : Function.Injective (fun e => (lab e, src e)))
    (hrank : Fintype.card V + 1 < m) :
    {a | ∀ p ∈ chart V, ¬ Realized src dst lab (F.d a) p} ∈ residual A := by
  let : LocallyCompactSpace (chart V) := chart_open.locallyCompactSpace
  refine avoid_residual (R := fun a p => Realized src dst lab (F.d a) p)
    (isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance) ?_ (F.dense_graph dst fold hrank)
  unfold Realized
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro e
  apply isClosed_eq
  · apply Continuous.add
    · fun_prop
    · apply Continuous.mul
      · fun_prop
      · exact (F.joint (lab e)).comp
          (show Continuous (fun p : A × ((V → ℝ) × ℝ) =>
            (p.1,p.2.1 (src e))) by fun_prop)
  · fun_prop

theorem Family.noFix_residual [Fintype ι] (F : Family A ι)
    (hrank : 1 < Fintype.card ι) :
    {a | ∀ x : ℝ, ¬ ∀ i, F.d a i x = 0} ∈ residual A := by
  have h := avoid_residual (R := fun a x => ∀ i, F.d a i x = 0)
    (isSigmaCompact_univ (X := ℝ)) (by
      simp only [ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_eq (F.joint i) continuous_const))
    (by simpa using F.dense_noFix hrank)
  simpa using h

def Generic (d : ι → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ¬ ∀ i, d i x = 0) ∧
  ∀ (v m : ℕ) (src dst : Fin m → Fin v) (lab : Fin m → ι),
    v + 1 < m → Function.Injective (fun e => (lab e, src e)) →
      ∀ p ∈ chart (Fin v), ¬ Realized src dst lab d p

private theorem resAll {W : Type} [Countable W] {R : A → W → Prop}
    (h : ∀ w, {a | R a w} ∈ residual A) :
    {a | ∀ w, R a w} ∈ residual A := by
  rw [ofPred_forall]
  exact countable_iInter_mem.mpr h

theorem Family.generic_residual [Fintype ι] (F : Family A ι) (hrank : 1 < Fintype.card ι) :
    {a | Generic (F.d a)} ∈ residual A := by
  unfold Generic
  rw [ofPred_and]
  apply Filter.inter_mem (F.noFix_residual hrank)
  refine resAll fun v => resAll fun m => resAll fun src => resAll fun dst => resAll fun lab => ?_
  by_cases h : v + 1 < m ∧ Function.Injective (fun e => (lab e, src e))
  · exact Filter.mem_of_superset
      (F.graph_residual dst h.2 (by simpa only [Fintype.card_fin] using h.1))
      (fun a ha _ _ => ha)
  · exact Filter.mem_of_superset Filter.univ_mem (fun _ _ hv hi => (h ⟨hv,hi⟩).elim)

theorem Family.generic_dense [Fintype ι] [BaireSpace A] (F : Family A ι)
    (hrank : 1 < Fintype.card ι) :
    Dense {a | Generic (F.d a)} :=
  dense_of_mem_residual (F.generic_residual hrank)

theorem Family.exists_generic [Fintype ι] [BaireSpace A] (F : Family A ι)
    (hrank : 1 < Fintype.card ι) {U : Set A} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ a ∈ U, Generic (F.d a) :=
  (F.generic_dense hrank).inter_open_nonempty U hu hn

omit [DecidableEq ι] in
theorem Generic.not_common {d : ι → ℝ → ℝ} (h : Generic d) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ¬ ∀ i, x + t * d i x = x := by
  intro hfix
  refine h.1 x (fun i => ?_)
  exact (mul_eq_zero.mp (add_left_cancel ((hfix i).trans (add_zero _).symm))).resolve_left ht

omit [DecidableEq ι] in
theorem Generic.edge_bound {v m : ℕ} {src dst : Fin m → Fin v} {lab : Fin m → ι}
    {d : ι → ℝ → ℝ} (h : Generic d) {x : Fin v → ℝ} (hx : Function.Injective x)
    {t : ℝ} (ht : t ≠ 0) (fold : Function.Injective (fun e => (lab e, src e)))
    (hedges : ∀ e, x (src e) + t * d (lab e) (x (src e)) = x (dst e)) : m ≤ v + 1 :=
  le_of_not_gt fun hr => h.2 v m src dst lab hr fold (x,t) ⟨hx,ht⟩ hedges

end Graph
end K1252.Path

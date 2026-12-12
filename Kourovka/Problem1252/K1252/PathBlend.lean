import K1252.PathCorner
import K1252.PathPerturb

/-! Smooth realization of a finite increasing partial permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

/-- Invariant at the last knot of a smoothed polygonal line. The lower derivative
bound reserves enough slope to add another segment of arbitrary positive slope. -/
private structure Blend (f : ℝ → ℝ) (s : Finset ℝ) (a k : ℝ) (D : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < k
  le : k ≤ 1
  ctrl : ∀ r, 0 < r → Controlled (D r)
  envelope : ∀ r, 0 < r → ∀ x, (k - 1) * (1 - gate r a x) ≤ deriv (D r) x
  approx : ∀ x ∈ s, Tendsto (fun r => D r x) (𝓝[>] 0) (𝓝 (f x - x))
  tail : ∀ x : ℝ, a ≤ x → Tendsto (fun r => D r x) (𝓝[>] 0) (𝓝 (f a - a))

private theorem const_controlled (c : ℝ) : Controlled (fun _ => c) := by
  refine ⟨fun _ => analyticAt_const, ⟨‖c‖,fun _ => le_rfl⟩, ⟨1,zero_lt_one,?_⟩, ?_, ?_⟩
  · simp
  · simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℝ)))
  · simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := (atBot : Filter ℝ)))

private theorem single_blend (f : ℝ → ℝ) (a : ℝ) :
    Blend f {a} a 1 (fun _ _ => f a - a) := by
  refine ⟨zero_lt_one,le_rfl,fun _ _ => const_controlled _,?_,?_,fun _ _ => tendsto_const_nhds⟩
  · intro r _ x
    simp
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact tendsto_const_nhds

private def augment (D : ℝ → ℝ → ℝ) (a b m r x : ℝ) :=
  D r x + (m - 1) * (tip r a x - tip r b x)

private theorem augment_deriv {D : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : Controlled (D r)) (a b m : ℝ) :
    deriv (augment D a b m r) = fun x =>
      deriv (D r) x + (m - 1) * (gate r a x - gate r b x) := by
  funext x
  exact ((hc.analytic x).differentiableAt.hasDerivAt.add
    (((tip_deriv hr a x).sub (tip_deriv hr b x)).const_mul (m - 1))).deriv

private theorem envelope_imp {d : ℝ → ℝ} {k a r : ℝ} (hk : k ≤ 1)
    (he : ∀ x, (k - 1) * (1 - gate r a x) ≤ deriv d x) :
    ∀ x, k ≤ 1 + deriv d x := by
  intro x
  nlinarith [(gate_bounds r a x).1,he x]

private theorem augment_envelope {f : ℝ → ℝ} {s : Finset ℝ} {a b k m : ℝ}
    {D : ℝ → ℝ → ℝ} (h : Blend f s a k D) (hab : a < b) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (min k m - 1) * (1 - gate r b x) ≤ deriv (augment D a b m r) x := by
  rw [augment_deriv hr (h.ctrl r hr)]
  have h₁ := mul_le_mul_of_nonneg_right
    (sub_le_sub_right (min_le_left k m) 1) (sub_nonneg.mpr (gate_bounds r a x).2)
  have h₂ := mul_le_mul_of_nonneg_right
    (sub_le_sub_right (min_le_right k m) 1) (sub_nonneg.mpr (gate_anti hr hab.le x))
  linarith [h.envelope r hr x]

private theorem augment_controlled {f : ℝ → ℝ} {s : Finset ℝ} {a b k m : ℝ}
    {D : ℝ → ℝ → ℝ} (h : Blend f s a k D) (hab : a < b) (hm : 0 < m)
    {r : ℝ} (hr : 0 < r) : Controlled (augment D a b m r) := by
  have hc := h.ctrl r hr
  refine ⟨?_,?_,⟨min k m, lt_min h.pos hm,
    envelope_imp ((min_le_left _ _).trans h.le) (augment_envelope h hab hr)⟩,?_,?_⟩
  · intro x
    exact (hc.analytic x).add (analyticAt_const.mul
      ((tip_analytic r a x).sub (tip_analytic r b x)))
  · obtain ⟨M,hM⟩ := hc.bounded
    refine ⟨M + ‖m-1‖ * (b-a+r),fun x => ?_⟩
    unfold augment
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (hM x) (mul_le_mul_of_nonneg_left (tip_gap hr hab.le x) (norm_nonneg _))
  · rw [augment_deriv hr hc]
    simpa using hc.deriv_top.add (((gate_top hr a).sub (gate_top hr b)).const_mul (m-1))
  · rw [augment_deriv hr hc]
    simpa using hc.deriv_bot.add (((gate_bot hr a).sub (gate_bot hr b)).const_mul (m-1))

private theorem next_blend {f : ℝ → ℝ} {s : Finset ℝ} {a b k : ℝ}
    {D : ℝ → ℝ → ℝ} (h : Blend f s a k D) (hab : a < b)
    (hmax : ∀ x ∈ s, x ≤ a) (hf : f a < f b) :
    ∃ k' D', Blend f (insert b s) b k' D' := by
  let m := (f b - f a) / (b - a)
  have hm : 0 < m := div_pos (sub_pos.mpr hf) (sub_pos.mpr hab)
  have htail (x : ℝ) (hx : b ≤ x) :
      Tendsto (fun r => augment D a b m r x) (𝓝[>] 0) (𝓝 (f b - b)) := by
    have he : f a - a + (m - 1) * (max (x - a) 0 - max (x - b) 0) = f b - b := by
      rw [max_eq_left (sub_nonneg.mpr (hab.le.trans hx)), max_eq_left (sub_nonneg.mpr hx),
        show x - a - (x - b) = b - a by ring, sub_mul,
        show m * (b - a) = f b - f a by exact div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      ring
    rw [← he]
    exact (h.tail x (hab.le.trans hx)).add
      (((tip_limit a x).sub (tip_limit b x)).const_mul (m-1))
  refine ⟨min k m,augment D a b m,lt_min h.pos hm,(min_le_left _ _).trans h.le,
    fun _ hr => augment_controlled h hab hm hr,
    fun _ hr => augment_envelope h hab hr, ?_,htail⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact htail _ le_rfl
  have hxa := hmax x hx
  have hxb := hxa.trans hab.le
  have hl := (h.approx x hx).add (((tip_limit a x).sub (tip_limit b x)).const_mul (m-1))
  rw [max_eq_right (sub_nonpos.mpr hxa),max_eq_right (sub_nonpos.mpr hxb),
    sub_self, mul_zero, add_zero] at hl
  exact hl

private theorem blend_exists (f : ℝ → ℝ) (s : Finset ℝ)
    (hm : StrictMonoOn f ↑s) (hs : s.Nonempty) :
    ∃ a ∈ s, (∀ x ∈ s, x ≤ a) ∧ ∃ k D, Blend f s a k D := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert b s hb ih =>
    refine ⟨b,Finset.mem_insert_self _ _,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_rfl
      · exact (hb x hx).le
    · rcases s.eq_empty_or_nonempty with rfl|hs
      · exact ⟨1,fun _ _ => f b - b,single_blend f b⟩
      obtain ⟨a,ha,hmax,k,D,h⟩ := ih (hm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) hs
      exact next_blend h (hb a ha) hmax
        (hm (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _) (hb a ha))

/-- Approximate any finite increasing partial permutation by an analytic displacement.
The lower bound on the slope is independent of the requested accuracy. -/
theorem approximate_partial (f : ℝ → ℝ) (s : Finset ℝ) (hm : StrictMonoOn f ↑s) :
    ∃ k : ℝ, 0 < k ∧ ∀ ε : ℝ, 0 < ε →
      ∃ d : ℝ → ℝ, Controlled d ∧ (∀ x, k ≤ 1 + deriv d x) ∧
        ∀ x ∈ s, ‖x + d x - f x‖ < ε := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · refine ⟨1,zero_lt_one,fun _ _ => ⟨fun _ => 0,const_controlled 0,?_,?_⟩⟩ <;> simp
  obtain ⟨a,_,_,k,D,h⟩ := blend_exists f s hm hs
  refine ⟨k,h.pos,fun ε hε => ?_⟩
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ s, ‖x + D r x - f x‖ < ε := by
    apply (Filter.eventually_all_finset s).mpr
    intro x hx
    have ht : Tendsto (fun r => ‖x + D r x - f x‖) (𝓝[>] 0) (𝓝 0) := by
      have hh := (((h.approx x hx).const_add x).sub_const (f x)).norm
      simpa only [add_sub_cancel,add_sub_cancel_left,sub_self,norm_zero] using hh
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨r,hr,ha⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨D r,h.ctrl r ha,envelope_imp h.le (h.envelope r ha),hr⟩

end K1252.Path

import K2180.Generic

/-! Simultaneous generic choices for a countable pseudogroup of partial charts.
The two coordinates are the parameters and the real input. -/

noncomputable section
namespace K2180.Generic
open Set Topology Filter Function TopologicalSpace

variable {κ ι : Type} {X : Type*} [TopologicalSpace X]

lemma partial_regular [T2Space X] (e : OpenPartialHomeomorph X X) :
    ∀ᶠ p in residual X, p ∈ e.source → e p = p → ∀ᶠ q in 𝓝 p, e q = q := by
  let U := {p | p ∈ e.source ∧ e p ≠ p}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    exact inter_mem (e.open_source.mem_nhds hp.1)
      (((e.continuousAt hp.1).ne_iff_eventually_ne continuousAt_id).mp hp.2)
  filter_upwards [coborder_mem_residual ho.isLocallyClosed] with p hp hsrc hfix
  have hn : p ∉ closure U := fun h => (mem_coborder_iff_imp.mp hp h).2 hfix
  filter_upwards [e.open_source.mem_nhds hsrc, isClosed_closure.isOpen_compl.mem_nhds hn]
    with q hq hu
  exact by_contradiction fun he => hu (subset_closure (show q ∈ U from ⟨hq, he⟩))

lemma partial_avoid (e : OpenPartialHomeomorph X X)
    {U : Set X} (ho : IsOpen U) (hd : Dense U) :
    ∀ᶠ p in residual X, p ∈ e.source → e p ∈ U := by
  let V := {p | p ∈ e.source ∧ e p ∈ U}
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    exact inter_mem (e.open_source.mem_nhds hp.1) ((e.continuousAt hp.1) (ho.mem_nhds hp.2))
  filter_upwards [coborder_mem_residual hv.isLocallyClosed] with p hp hsrc
  suffices p ∈ closure V from (mem_coborder_iff_imp.mp hp this).2
  apply mem_closure_iff.mpr
  intro W hw hpw
  have he := e.isOpen_image_of_subset_source (hw.inter e.open_source) inter_subset_right
  obtain ⟨_, ⟨q, ⟨hq, hq'⟩, rfl⟩, hu⟩ :=
    dense_iff_inter_open.mp hd _ he ⟨e p, p, ⟨hpw,hsrc⟩, rfl⟩
  exact ⟨q,hq,hq',hu⟩

lemma residual_section {U : Set (X × ℝ)} (h : U ∈ residual (X × ℝ)) :
    ∀ᶠ f in residual X, ∀ᶠ x in residual ℝ, (f,x) ∈ U := by
  obtain ⟨S,ho,hd,hc,hs⟩ := mem_residual_iff.mp h
  have aux : ∀ᶠ f in residual X, ∀ V ∈ S, Dense {x : ℝ | (f,x) ∈ V} := by
    apply (eventually_countable_ball hc).mpr
    intro V hv
    have hb : ∀ᶠ f in residual X, ∀ B ∈ countableBasis ℝ,
        f ∈ Prod.fst '' (V ∩ Prod.snd ⁻¹' B) := by
      apply (eventually_countable_ball (countable_countableBasis ℝ)).mpr
      intro B hB
      have op := isOpen_of_mem_countableBasis hB
      apply residual_of_dense_open
        (isOpenMap_fst _ ((ho V hv).inter (op.preimage continuous_snd)))
      apply dense_iff_inter_open.mpr
      intro T to' tn
      obtain ⟨p, ⟨h₁,h₂⟩,h₃⟩ := dense_iff_inter_open.mp (hd V hv) _ (to'.prod op)
        (tn.prod (nonempty_of_mem_countableBasis hB))
      exact ⟨p.1,h₁,p,⟨h₃,h₂⟩,rfl⟩
    filter_upwards [hb] with f hf
    refine (isBasis_countableBasis ℝ).dense_iff.mpr ?_
    intro B hB _
    obtain ⟨⟨g,x⟩,⟨hg,hx⟩,rfl⟩ := hf B hB
    exact ⟨x,hx,hg⟩
  filter_upwards [aux] with f hf
  have hx : ∀ᶠ x in residual ℝ, ∀ V ∈ S, (f,x) ∈ V := by
    apply (eventually_countable_ball hc).mpr
    exact fun V hv => residual_of_dense_open
      ((ho V hv).preimage (continuous_const.prodMk continuous_id)) (hf V hv)
  exact hx.mono fun _ h' => hs (mem_sInter.mpr h')

variable [Countable κ] [Countable ι]

theorem residual_regular (C : κ → Chart) :
    ∀ᶠ f : Env ι in residual _, ∀ᶠ x in residual ℝ, Regular C f x := by
  apply residual_section (U := {p : Point ι | Regular C p.1 p.2})
  exact eventually_countable_forall.mpr fun w => partial_regular (w.run C)

def Avoids (C : κ → Chart) (f : Env ι) (x : ℝ) (F : Set ℝ) : Prop :=
  ∀ w : Code κ ι, (f,x) ∈ (w.run C).source → (w.run C (f,x)).2 ∉ F

theorem residual_avoids (C : κ → Chart) {F : Set ℝ} (hF : IsNowhereDense F) :
    ∀ᶠ f : Env ι in residual _, ∀ᶠ x in residual ℝ, Avoids C f x F := by
  apply residual_section (U := {p : Point ι | Avoids C p.1 p.2 F})
  have hd : Dense ((closure F)ᶜ) := interior_eq_empty_iff_dense_compl.mp hF
  apply eventually_countable_forall.mpr
  intro w
  have ha := partial_avoid (w.run C)
    (isClosed_closure.isOpen_compl.preimage continuous_snd)
    (hd.preimage isOpenMap_snd)
  exact ha.mono fun _ hp hs h => hp hs (subset_closure h)

theorem generic_choices {ν : Type} [Countable ν] (C : κ → Chart)
    (F : ν → Set ℝ) (hF : ∀ n, IsNowhereDense (F n)) :
    ∀ᶠ f : Env ι in residual _, ∀ᶠ x in residual ℝ,
      Regular C f x ∧ ∀ n, Avoids C f x (F n) := by
  have he : ∀ᶠ f : Env ι in residual _, ∀ n, ∀ᶠ x in residual ℝ, Avoids C f x (F n) :=
    eventually_countable_forall.mpr fun n => residual_avoids C (hF n)
  filter_upwards [he, residual_regular (ι := ι) C] with f hf hg
  exact hg.and (eventually_countable_forall.mpr hf)

theorem generic_exists {ν : Type} [Countable ν] (C : κ → Chart)
    (F : ν → Set ℝ) (hF : ∀ n, IsNowhereDense (F n)) :
    ∃ f : Env ι, ∀ᶠ x in residual ℝ,
      Regular C f x ∧ ∀ n, Avoids C f x (F n) :=
  (dense_of_mem_residual (generic_choices C F hF)).nonempty

end K2180.Generic

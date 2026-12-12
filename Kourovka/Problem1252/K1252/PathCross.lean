import Mathlib

/-!
Ordered actions along a real path. A compact set of candidate orders records the
possible comparisons when a free point approaches a collision.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

section Crossing

variable {O : Type} [TopologicalSpace O] [CompactSpace O]

/-- A diagram of pointed tests over a time and a basepoint. The relation R records the
order of a free point and may be empty at a point with a stabilizer. -/
def failed (R : ℝ → ℝ → O → Prop) (bad : Set O) : Set ((ℝ × ℝ) × O) :=
  {q | 0 < q.1.1 ∧ q.1.1 ≤ 1 ∧ R q.1.1 q.1.2 q.2 ∧ q.2 ∈ bad}

theorem first_crossing {R : ℝ → ℝ → O → Prop} {bad : Set O}
    (hc : IsClosed bad) (hne : (failed R bad).Nonempty)
    {δ M : ℝ} (hp : 0 < δ)
    (hb : ∀ q ∈ failed R bad, δ ≤ q.1.1 ∧ q.1.2 ∈ Icc (-M) M) :
    ∃ t p o, t ∈ Ioc (0:ℝ) 1 ∧ o ∈ bad ∧ ((t,p),o) ∈ closure (failed R bad) ∧
      ∀ t' : ℝ, 0 < t' → t' < t → ∀ p' o', R t' p' o' → o' ∉ bad := by
  have hK : IsCompact ((Icc δ 1 ×ˢ Icc (-M) M) ×ˢ (univ : Set O)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hsub : closure (failed R bad) ⊆ ((Icc δ 1 ×ˢ Icc (-M) M) ×ˢ bad) := by
    apply closure_minimal _ ((isClosed_Icc.prod isClosed_Icc).prod hc)
    intro q hq
    exact ⟨⟨⟨(hb q hq).1,hq.2.1⟩,(hb q hq).2⟩,hq.2.2.2⟩
  have hk' : IsCompact (closure (failed R bad)) :=
    hK.of_isClosed_subset isClosed_closure (fun _ h => ⟨(hsub h).1,mem_univ _⟩)
  obtain ⟨⟨⟨t,p⟩,o⟩, hq, hmin⟩ := hk'.exists_isMinOn (hne.mono subset_closure)
    (f := fun q => q.1.1) (by fun_prop)
  have b := hsub hq
  refine ⟨t,p,o,⟨hp.trans_le b.1.1.1,b.1.1.2⟩,b.2,hq,?_⟩
  intro s hs hst y u hu hbad
  exact hst.not_ge (isMinOn_iff.mp hmin ((s,y),u) (subset_closure
    (show ((s,y),u) ∈ failed R bad from ⟨hs,hst.le.trans b.1.1.2,hu,hbad⟩)))
end Crossing

section Signs
variable {G : Type} [Group G]

/-- A positive cone presented by its discrete coordinates. -/
def Positive (s : G → Bool) : Prop :=
  s 1 = false ∧ (∀ g, g ≠ 1 → (s g⁻¹ = true ↔ s g = false)) ∧
  (∀ g h, s g = true → s h = true → s (g*h) = true)

def signAt (ρ : G → ℝ → ℝ) (x : ℝ) (g : G) : Bool :=
  decide (x < ρ g x)

def FreePoint (ρ : G → ℝ → ℝ) (x : ℝ) : Prop := ∀ g, g ≠ 1 → ρ g x ≠ x

structure Action (ρ : G → ℝ → ℝ) : Prop where
  one : ∀ x, ρ 1 x = x
  mul : ∀ g h x, ρ (g*h) x = ρ h (ρ g x)
  inc : ∀ g, StrictMono (ρ g)
  cont : ∀ g, Continuous (ρ g)

theorem Action.sign_positive {ρ : G → ℝ → ℝ} (ha : Action ρ) {x : ℝ}
    (hx : FreePoint ρ x) : Positive (signAt ρ x) := by
  refine ⟨by simp [signAt, ha.one], ?_, ?_⟩
  · intro g hg
    simp only [signAt, decide_eq_true_eq, decide_eq_false_iff_not]
    have he : ρ g (ρ g⁻¹ x) = x := by rw [← ha.mul, inv_mul_cancel, ha.one]
    rw [← (ha.inc g).lt_iff_lt, he]
    exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.mp h) (hx g hg)⟩
  · intro g h hg hh
    simp only [signAt, decide_eq_true_eq] at hg hh ⊢
    rw [ha.mul]
    exact hh.trans (ha.inc h hg)

theorem positive_closed : IsClosed {s : G → Bool | Positive s} := by
  have hval (g : G) (b : Bool) : IsClosed {s : G → Bool | s g = b} :=
    isClosed_eq (continuous_apply _) continuous_const
  have hne (g : G) (b : Bool) : IsClosed {s : G → Bool | s g ≠ b} :=
    (isClosed_discrete {t : Bool | t ≠ b}).preimage
      (show Continuous (fun s : G → Bool => s g) from continuous_apply g)
  unfold Positive
  simp only [ofPred_and, ofPred_forall]
  refine (hval 1 false).inter (IsClosed.inter ?_ ?_)
  · apply isClosed_iInter
    intro g
    apply isClosed_iInter
    intro _
    have hiff (A B : Prop) : (A ↔ B) ↔ (A → B) ∧ (B → A) :=
      ⟨fun h => ⟨h.mp,h.mpr⟩,fun h => ⟨h.1,h.2⟩⟩
    simp only [hiff, imp_iff_not_or, ofPred_and, ofPred_or]
    exact ((hne _ _).union (hval _ _)).inter ((hne _ _).union (hval _ _))
  · apply isClosed_iInter
    intro g
    apply isClosed_iInter
    intro h
    simp only [imp_iff_not_or, ofPred_or]
    exact (hne _ _).union ((hne _ _).union (hval _ _))

/-- Right-hand stabilizer signs. The argument below uses eventual strict movement. -/
def germ (ρ : G → ℝ → ℝ) (p : ℝ) (g : G) : Bool := by
  classical
  exact decide (∀ᶠ x in 𝓝[>] p, x < ρ g x)

def regularGerms (ρ : G → ℝ → ℝ) : Prop :=
  ∀ (p : ℝ) (g : G), g ≠ 1 →
    (∀ᶠ x in 𝓝[>] p, x < ρ g x) ∨ (∀ᶠ x in 𝓝[>] p, ρ g x < x)

def RefinesAt (ρ : G → ℝ → ℝ) (p : ℝ) (s : G → Bool) : Prop :=
  ∀ g, (p < ρ g p → s g = true) ∧ (ρ g p < p → s g = false)

def shift (w : G) (s : G → Bool) : G → Bool := fun g => s (w*g*w⁻¹)

theorem Action.shift_sign {ρ : G → ℝ → ℝ} (ha : Action ρ) (w : G) (p : ℝ) :
    shift w (signAt ρ p) = signAt ρ (ρ w p) := by
  funext g
  have hw : ρ w⁻¹ (ρ w p) = p := by rw [← ha.mul, mul_inv_cancel, ha.one]
  simp only [shift, signAt, ha.mul]
  have he : p < ρ w⁻¹ (ρ g (ρ w p)) ↔ ρ w p < ρ g (ρ w p) := by
    simpa only [hw] using
      ((ha.inc w⁻¹).lt_iff_lt (a := ρ w p) (b := ρ g (ρ w p)))
  simp [he]

theorem Action.germ_invariant {ρ : G → ℝ → ℝ} (ha : Action ρ)
    {p : ℝ} {w : G} (hw : ρ w p = p) :
    shift w (germ ρ p) = germ ρ p := by
  have hv : ρ w⁻¹ p = p := by
    calc
      ρ w⁻¹ p = ρ w⁻¹ (ρ w p) := by rw [hw]
      _ = p := by rw [← ha.mul, mul_inv_cancel, ha.one]
  have ht (v : G) (h : ρ v p = p) : Tendsto (ρ v) (𝓝[>] p) (𝓝[>] p) := by
    rw [tendsto_nhdsWithin_iff]
    have ht₀ : Tendsto (ρ v) (𝓝[>] p) (𝓝 (ρ v p)) :=
      (ha.cont v).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [h] at ht₀
    refine ⟨ht₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [mem_Ioi,h] using (ha.inc v (show p < x from hx))
  funext g
  have he (v h : G) (hv' : ρ v p = p) :
      (∀ᶠ x in 𝓝[>] p, x < ρ h x) →
        (∀ᶠ x in 𝓝[>] p, x < ρ (v*h*v⁻¹) x) := by
    intro hh
    filter_upwards [(ht v hv').eventually hh] with x hx
    simpa only [← ha.mul, mul_inv_cancel, ha.one] using (ha.inc v⁻¹ hx)
  have ht' : (∀ᶠ x in 𝓝[>] p, x < ρ (w*g*w⁻¹) x) ↔
      (∀ᶠ x in 𝓝[>] p, x < ρ g x) := by
    refine ⟨?_,he w g hw⟩
    intro h
    have hi := he w⁻¹ (w*g*w⁻¹) hv h
    rw [show w⁻¹ * (w*g*w⁻¹) * (w⁻¹)⁻¹ = g by group] at hi
    exact hi
  simp [shift, germ, ht']

theorem Action.germ_limit {ρ : G → ℝ → ℝ} (ha : Action ρ) (hr : regularGerms ρ)
    (p : ℝ) : Tendsto (signAt ρ) (𝓝[>] p) (𝓝 (germ ρ p)) := by
  apply tendsto_pi_nhds.mpr
  intro g
  apply tendsto_nhds_of_eventually_eq
  by_cases h : g = 1
  · simp [h, signAt, germ, ha.one]
    exact Filter.NeBot.ne inferInstance
  rcases hr p g h with he|he
  · filter_upwards [he] with x hx
    simp [germ, he, signAt, hx]
  · have hn : ¬ (∀ᶠ x in 𝓝[>] p, x < ρ g x) := by
      intro h'
      obtain ⟨x,h₁,h₂⟩ := (he.and h').exists
      exact h₁.not_gt h₂
    filter_upwards [he] with x hx
    simp [germ, hn, signAt, hx.not_gt]

theorem analytic_germs {ρ : G → ℝ → ℝ} (ha : Action ρ)
    (hρ : ∀ g, AnalyticOnNhd ℝ (ρ g) univ)
    (hf : ∀ g, g ≠ 1 → ρ g ≠ id) : regularGerms ρ := by
  intro p g hg
  have hmov : ∀ᶠ y in 𝓝[≠] p, ρ g y ≠ y := by
    by_contra hn
    exact hf g hg ((hρ g).eq_of_frequently_eq analyticOnNhd_id (z₀ := p) hn)
  have hright : ∀ᶠ y in 𝓝[>] p, ρ g y ≠ y :=
    hmov.filter_mono (nhdsWithin_mono _ (fun _ hy => ne_of_gt hy))
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  by_cases h : ∀ y ∈ Ioo p u, y < ρ g y
  · exact Or.inl (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u, hu, h⟩)
  · push Not at h
    obtain ⟨a,ha',ha''⟩ := h
    right
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u,hu,?_⟩
    intro b hb
    change ρ g b < b
    by_contra! h'
    obtain ⟨x,hx,he⟩ := isPreconnected_Ioo.intermediate_value₂ ha' hb
      (ha.cont g).continuousOn continuousOn_id ha'' h'
    exact hs hx he

theorem dense_free [Countable G] {ρ : G → ℝ → ℝ}
    (ha : Action ρ) (hr : regularGerms ρ) :
    Dense {x | FreePoint ρ x} := by
  have he : {x | FreePoint ρ x} = ⋂ g : {g : G // g ≠ 1}, {x | ρ g.val x ≠ x} := by
    ext x
    simp [FreePoint]
  rw [he]
  refine dense_iInter_of_isOpen (fun g => isOpen_ne_fun (ha.cont _) continuous_id) ?_
  intro g
  rw [dense_iff_inter_open]
  rintro U hu ⟨a,ha⟩
  have hU : ∀ᶠ x in 𝓝[>] a, x ∈ U := mem_nhdsWithin_of_mem_nhds (hu.mem_nhds ha)
  rcases hr a g.val g.property with h|h
  · obtain ⟨x,hx,hx'⟩ := (hU.and h).exists
    exact ⟨x,hx,hx'.ne'⟩
  · obtain ⟨x,hx,hx'⟩ := (hU.and h).exists
    exact ⟨x,hx,hx'.ne⟩

theorem Action.shift_free {ρ : G → ℝ → ℝ} (ha : Action ρ) (w : G) {p : ℝ}
    (hp : FreePoint ρ p) : FreePoint ρ (ρ w p) := by
  intro g hg he
  apply hp (w*g*w⁻¹)
  · intro hc
    exact hg (calc g = w⁻¹ * (w*g*w⁻¹) * w := by group
                   _ = 1 := by rw [hc, mul_one, inv_mul_cancel])
  · rw [ha.mul, ha.mul, he, ← ha.mul, mul_inv_cancel, ha.one]

theorem sign_continuousAt {ρ : ℝ → G → ℝ → ℝ}
    (ha : ∀ t, Action (ρ t))
    (hc : ∀ g, Continuous (fun q : ℝ × ℝ => ρ q.1 g q.2))
    {t p : ℝ} (hp : FreePoint (ρ t) p) :
    ContinuousAt (fun q : ℝ × ℝ => signAt (ρ q.1) q.2) (t,p) := by
  rw [ContinuousAt, tendsto_pi_nhds]
  intro g
  apply tendsto_nhds_of_eventually_eq
  by_cases he : g = 1
  · exact Eventually.of_forall fun q => by simp [he, signAt, fun s => (ha s).one]
  rcases lt_or_gt_of_ne (hp g he) with h|h
  · have hm : {q : ℝ × ℝ | ρ q.1 g q.2 < q.2} ∈ 𝓝 (t,p) :=
      (isOpen_lt (hc g) continuous_snd).mem_nhds h
    filter_upwards [hm] with q hq
    change ρ q.1 g q.2 < q.2 at hq
    simp [signAt, h.not_gt, hq.not_gt]
  · have hm : {q : ℝ × ℝ | q.2 < ρ q.1 g q.2} ∈ 𝓝 (t,p) :=
      (isOpen_lt continuous_snd (hc g)).mem_nhds h
    filter_upwards [hm] with q hq
    change q.2 < ρ q.1 g q.2 at hq
    simp [signAt, h, hq]

def tagged (ρ : ℝ → G → ℝ → ℝ) (t p : ℝ) (s : G → Bool) : Prop :=
  FreePoint (ρ t) p ∧ signAt (ρ t) p = s

theorem limit_refines {ρ : ℝ → G → ℝ → ℝ}
    (hc : ∀ g, Continuous (fun q : ℝ × ℝ => ρ q.1 g q.2))
    {bad : Set (G → Bool)} {t p : ℝ} {s : G → Bool}
    (hq : ((t,p),s) ∈ closure (failed (tagged ρ) bad)) :
    RefinesAt (ρ t) p s := by
  intro g
  let U : Set ((ℝ × ℝ) × (G → Bool)) :=
    {q | ρ q.1.1 g q.1.2 ≤ q.1.2} ∪ {q | q.2 g = true}
  let V : Set ((ℝ × ℝ) × (G → Bool)) :=
    {q | q.1.2 ≤ ρ q.1.1 g q.1.2} ∪ {q | q.2 g = false}
  have hU : IsClosed U := (isClosed_le ((hc g).comp continuous_fst) (by fun_prop)).union
    (isClosed_eq (by fun_prop) continuous_const)
  have hV : IsClosed V := (isClosed_le (by fun_prop) ((hc g).comp continuous_fst)).union
    (isClosed_eq (by fun_prop) continuous_const)
  have hs : failed (tagged ρ) bad ⊆ U ∩ V := by
    intro q h
    have he := h.2.2.1.2
    constructor
    · rcases le_or_gt (ρ q.1.1 g q.1.2) q.1.2 with h₁|h₁
      · exact Or.inl h₁
      · exact Or.inr (show q.2 g = true by rw [← he]; simp [signAt,h₁])
    · rcases le_or_gt q.1.2 (ρ q.1.1 g q.1.2) with h₁|h₁
      · exact Or.inl h₁
      · exact Or.inr (show q.2 g = false by rw [← he]; simp [signAt,h₁.not_gt])
  have hh := closure_minimal hs (hU.inter hV) hq
  exact ⟨fun h => Or.resolve_left hh.1 h.not_ge, fun h => Or.resolve_left hh.2 h.not_ge⟩

theorem good_of_earlier {ρ : ℝ → G → ℝ → ℝ}
    (ha : ∀ t, Action (ρ t))
    (hc : ∀ g, Continuous (fun q : ℝ × ℝ => ρ q.1 g q.2))
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, Dense {x | FreePoint (ρ t) x})
    {bad : Set (G → Bool)} (ho : IsOpen bad) {t p : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hp : FreePoint (ρ t) p)
    (he : ∀ t' : ℝ, 0 < t' → t' < t → ∀ p' o', tagged ρ t' p' o' → o' ∉ bad) :
    signAt (ρ t) p ∉ bad := by
  intro hbad
  have hnb := (sign_continuousAt ha hc hp) (ho.mem_nhds hbad)
  rw [nhds_prod_eq] at hnb
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hnb
  have htime : U ∩ Ioi 0 ∈ 𝓝[<] t := inter_mem
    (mem_nhdsWithin_of_mem_nhds hU) (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1))
  obtain ⟨s,⟨hs,hs0⟩,hst⟩ := Filter.nonempty_of_mem (inter_mem htime self_mem_nhdsWithin)
  change s < t at hst
  obtain ⟨x,hx,hVx⟩ := (hd s ⟨hs0,hst.le.trans ht.2⟩).inter_nhds_nonempty hV
  exact he s hs0 hst x _ ⟨hx,rfl⟩ (hUV (show (s,x) ∈ U ×ˢ V from ⟨hs,hVx⟩))

theorem free_right_mem {D : Set ℝ} (hd : Dense D) {S : Set ℝ} {p : ℝ}
    (hS : S ∈ 𝓝[>] p) : (D ∩ S).Nonempty := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  obtain ⟨x,hx,hx'⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hb)
  exact ⟨x,hx,hs hx'⟩

theorem germ_member {ρ : G → ℝ → ℝ}
    (ha : Action ρ) (hr : regularGerms ρ)
    (hd : Dense {x | FreePoint ρ x}) (p : ℝ) {C : Set (G → Bool)}
    (hC : IsClosed C) (h : ∀ x, FreePoint ρ x → signAt ρ x ∈ C) :
    germ ρ p ∈ C := by
  by_contra hn
  have hm := (ha.germ_limit hr p) (hC.isOpen_compl.mem_nhds hn)
  obtain ⟨x, hx, hnot⟩ := free_right_mem hd hm
  exact hnot (h x hx)

theorem Action.germ_refines {ρ : G → ℝ → ℝ} (ha : Action ρ) (p : ℝ) :
    RefinesAt ρ p (germ ρ p) := by
  intro g
  constructor
  · intro h
    have hx : ∀ᶠ x in 𝓝[>] p, x < ρ g x :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_id (ha.cont g)).mem_nhds h)
    simp [germ,hx]
  · intro h
    have hx : ∀ᶠ x in 𝓝[>] p, ρ g x < x :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ha.cont g) continuous_id).mem_nhds h)
    have hn : ¬ (∀ᶠ x in 𝓝[>] p, x < ρ g x) := by
      intro h'
      obtain ⟨x, h₁, h₂⟩ := (hx.and h').exists
      exact h₁.not_gt h₂
    simp [germ,hn]

/-- At the first failure there are two refinements. One fails the open-and-closed test at
the base point. The other passes at every translated centre and its stabilizer signs are
invariant under conjugation. -/
theorem crossing {ρ : ℝ → G → ℝ → ℝ}
    (ha : ∀ t, Action (ρ t))
    (hc : ∀ g, Continuous (fun q : ℝ × ℝ => ρ q.1 g q.2))
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, Dense {x | FreePoint (ρ t) x})
    (hr : ∀ t ∈ Ioc (0:ℝ) 1, regularGerms (ρ t))
    {bad : Set (G → Bool)} (hbad : IsClopen bad)
    (hne : (failed (tagged ρ) bad).Nonempty)
    {δ M : ℝ} (hp : 0 < δ)
    (hb : ∀ q ∈ failed (tagged ρ) bad, δ ≤ q.1.1 ∧ q.1.2 ∈ Icc (-M) M) :
    ∃ (t p : ℝ) (a b : G → Bool), t ∈ Ioc (0:ℝ) 1 ∧
      Positive a ∧ Positive b ∧ RefinesAt (ρ t) p a ∧ RefinesAt (ρ t) p b ∧
      a ∈ bad ∧ (∀ w, shift w b ∉ bad) ∧
      ∀ w, ρ t w p = p → shift w b = b := by
  obtain ⟨t,p,a,ht,hfail,hq,he⟩ := first_crossing hbad.isClosed hne hp hb
  have pa : Positive a := by
    have hs : failed (tagged ρ) bad ⊆ Prod.snd ⁻¹' {s : G → Bool | Positive s} := by
      intro q h
      change Positive q.2
      rw [← h.2.2.1.2]
      exact (ha _).sign_positive h.2.2.1.1
    exact closure_minimal hs (positive_closed.preimage continuous_snd) hq
  have pb : Positive (germ (ρ t) p) :=
    germ_member (ha t) (hr t ht) (hd t ht) p positive_closed
      (fun _ hx => (ha t).sign_positive hx)
  refine ⟨t,p,a,germ (ρ t) p,ht,pa,pb,limit_refines hc hq,
    (ha t).germ_refines p,hfail,?_,fun _ hw => (ha t).germ_invariant hw⟩
  intro w
  have hshift : Continuous (shift w : (G → Bool) → G → Bool) :=
    continuous_pi fun _ => continuous_apply _
  refine germ_member (ha t) (hr t ht) (hd t ht) p
    (hbad.isOpen.isClosed_compl.preimage hshift) ?_
  intro x hx
  change shift w (signAt (ρ t) x) ∉ bad
  rw [(ha t).shift_sign]
  exact good_of_earlier ha hc hd hbad.isOpen ht ((ha t).shift_free w hx) he

end Signs
end K1252.Path

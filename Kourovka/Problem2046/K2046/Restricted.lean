import K2046.SDTopology

/-! Constant-factor restricted product and the semidirect group acting on a power. -/

noncomputable section
namespace K2046

open Topology TopologicalSpace Filter
open scoped RestrictedProduct

variable (I : Type) {L : Type} [Group L] (K : Subgroup L)
    (H : Type) [Group H] [MulAction H I]

/-- Restricted product over I relative to the subgroup K in every coordinate. -/
abbrev RP := Πʳ _i : I, [L, K]

private def reindexed (h : H) (r : RP I K) : RP I K :=
  ⟨fun i => r (h⁻¹ • i), (MulAction.toPerm h⁻¹ : Equiv.Perm I).injective.tendsto_cofinite r.2⟩

private def reindexAut (h : H) : MulAut (RP I K) where
  toFun := reindexed I K H h
  invFun := reindexed I K H h⁻¹
  left_inv r := by
    apply RestrictedProduct.ext
    intro i
    change r (h⁻¹ • (h⁻¹)⁻¹ • i) = r i
    simp
  right_inv r := by
    apply RestrictedProduct.ext
    intro i
    change r ((h⁻¹)⁻¹ • h⁻¹ • i) = r i
    simp
  map_mul' _ _ := rfl

/-- The action on the restricted product by permutation of coordinates. -/
def reindex : H →* MulAut (RP I K) where
  toFun := reindexAut I K H
  map_one' := by
    apply MulEquiv.ext
    intro r
    apply RestrictedProduct.ext
    intro i
    change r ((1 : H)⁻¹ • i) = r i
    simp
  map_mul' h g := by
    apply MulEquiv.ext
    intro r
    apply RestrictedProduct.ext
    intro i
    change r ((h * g)⁻¹ • i) = r (g⁻¹ • h⁻¹ • i)
    simp [mul_smul]

@[simp]
theorem reindex_apply (h : H) (r : RP I K) (i : I) :
    reindex I K H h r i = r (h⁻¹ • i) := rfl

abbrev RH := RP I K ⋊[reindex I K H] H

/-- The subgroup with no exceptional coordinates. -/
def rhStab : Subgroup (RH I K H) where
  carrier := {s | ∀ i, s.left i ∈ K}
  one_mem' _ := K.one_mem
  mul_mem' {s _t} hs ht i := K.mul_mem (hs i) (ht (s.right⁻¹ • i))
  inv_mem' {s} hs i := K.inv_mem (hs ((s.right⁻¹)⁻¹ • i))

@[simp]
theorem mem_rhStab {s : RH I K H} : s ∈ rhStab I K H ↔ ∀ i, s.left i ∈ K := Iff.rfl

variable {Y : Type} [MulAction L Y]

instance rhMulAction : MulAction (RH I K H) (I → Y) where
  smul s y i := s.left i • y (s.right⁻¹ • i)
  one_smul y := by
    funext i
    change (1 : L) • y ((1 : H)⁻¹ • i) = y i
    simp
  mul_smul s t y := by
    funext i
    change (s.left i * t.left (s.right⁻¹ • i)) • y ((s.right * t.right)⁻¹ • i) =
      s.left i • t.left (s.right⁻¹ • i) • y (t.right⁻¹ • s.right⁻¹ • i)
    simp [mul_smul]

theorem rh_smul_apply (s : RH I K H) (y : I → Y) (i : I) :
    (s • y) i = s.left i • y (s.right⁻¹ • i) := rfl

theorem rhStab_transitive (h : ∀ x y : Y, ∃ k : K, (k : L) • x = y)
    (x y : I → Y) : ∃ s ∈ rhStab I K H, s • x = y := by
  choose k hk using fun i => h (x i) (y i)
  let r : RP I K := ⟨fun i => (k i).1, .of_forall fun i => (k i).2⟩
  refine ⟨⟨r, 1⟩, fun i => (k i).2, ?_⟩
  funext i
  change ((k i) : L) • x ((1 : H)⁻¹ • i) = y i
  simpa using hk i

variable [TopologicalSpace L]

instance rpTotallyDisconnected [TotallyDisconnectedSpace L] :
    TotallyDisconnectedSpace (RP I K) :=
  totallyDisconnected_of_continuous_injective
    (RestrictedProduct.continuous_coe (R := fun _ : I => L)
      (A := fun _ => (K : Set L)) (𝓕 := cofinite)) DFunLike.coe_injective

theorem rp_isTopologicalGroup [IsTopologicalGroup L] (hK : IsOpen (K : Set L)) :
    IsTopologicalGroup (RP I K) := by
  let : Fact (∀ _i : I, IsOpen (K : Set L)) := ⟨fun _ => hK⟩
  infer_instance

theorem rp_locallyCompactSpace [IsTopologicalGroup L] (hK : IsOpen (K : Set L))
    (hc : IsCompact (K : Set L)) : LocallyCompactSpace (RP I K) := by
  let : Fact (∀ _i : I, IsOpen (K : Set L)) := ⟨fun _ => hK⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  infer_instance

/-- Cover the restricted product by countably many open subspaces with
the topology induced from the unrestricted power. -/
theorem rp_secondCountableTopology [Countable I] [SecondCountableTopology L]
    (hK : IsOpen (K : Set L)) : SecondCountableTopology (RP I K) := by
  classical
  let A : I → Set L := fun _ => K
  let S : Finset I → Set I := fun t => (t : Set I)ᶜ
  have hS (t : Finset I) : cofinite ≤ 𝓟 (S t) :=
    le_principal_iff.mpr t.finite_toSet.compl_mem_cofinite
  let j (t : Finset I) := RestrictedProduct.inclusion (fun _ => L) A (hS t)
  have hj (t : Finset I) : IsOpenEmbedding (j t) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal (fun _ => hK) (hS t)
  let hSC (t : Finset I) : SecondCountableTopology (Set.range (j t)) := by
    have : SecondCountableTopology (Πʳ i : I, [L, A i]_[𝓟 (S t)]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (hj t).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (U := fun t => Set.range (j t)) (fun t => (hj t).isOpen_range) ?_
  refine Set.eq_univ_of_forall fun r => ?_
  have hfin : {i | r i ∉ K}.Finite := eventually_cofinite.mp r.2
  refine Set.mem_iUnion.mpr ⟨hfin.toFinset, ?_⟩
  refine ⟨⟨r.1, ?_⟩, rfl⟩
  intro i hi
  by_contra hn
  exact hi (hfin.mem_toFinset.mpr hn)

variable [TopologicalSpace H]

theorem rhStab_isOpen (hK : IsOpen (K : Set L)) :
    IsOpen (rhStab I K H : Set (RH I K H)) :=
  (RestrictedProduct.isOpen_forall_mem (R := fun _ : I => L)
    (A := fun _ => (K : Set L)) (fun _ => hK)).preimage (sd_continuous_left (reindex I K H))

theorem rhStab_isCompact [CompactSpace H] (hc : IsCompact (K : Set L)) :
    IsCompact (rhStab I K H : Set (RH I K H)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let j : (I → K) → RP I K :=
    RestrictedProduct.structureMap (fun _ => L) (fun _ => (K : Set L)) cofinite
  have hj : Continuous j := RestrictedProduct.isEmbedding_structureMap.continuous
  let f : (I → K) × H → RH I K H := fun p => ⟨j p.1, p.2⟩
  have hf : Continuous f :=
    sd_continuous_mk (reindex I K H) (hj.comp continuous_fst) continuous_snd
  have hr : Set.range f = (rhStab I K H : Set (RH I K H)) := by
    ext s
    constructor
    · rintro ⟨p, rfl⟩
      exact fun i => (p.1 i).2
    · intro hs
      exact ⟨⟨fun i => ⟨s.left i, hs i⟩, s.right⟩, rfl⟩
  rw [← hr]
  exact isCompact_range hf

variable [TopologicalSpace I] [DiscreteTopology I] [ContinuousSMul H I] [IsTopologicalGroup H]

private theorem continuous_variable_eval {X Z : Type} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → I → Z} {i : X → I}
    (hf : Continuous f) (hi : Continuous i) : Continuous fun x => f x (i x) := by
  have h : Continuous (fun p : (I → Z) × I => p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun j => continuous_apply j
  exact h.comp (hf.prodMk hi)

instance rhContinuousSMul [TopologicalSpace Y] [ContinuousSMul L Y] :
    ContinuousSMul (RH I K H) (I → Y) where
  continuous_smul := by
    refine continuous_pi fun i => ?_
    have hr : Continuous (fun p : RH I K H × (I → Y) => p.1.right) :=
      (sd_continuous_right (reindex I K H)).comp continuous_fst
    have hl : Continuous (fun p : RH I K H × (I → Y) => p.1.left i) :=
      (RestrictedProduct.continuous_eval i).comp
        ((sd_continuous_left (reindex I K H)).comp continuous_fst)
    exact hl.smul (continuous_variable_eval I continuous_snd
      (hr.inv.smul (continuous_const (y := i))))

/-- On each piece with a fixed finite set of possible exceptions, all
reindexed tuples lie in one piece. Each exceptional index has a finite H-orbit. -/
theorem continuous_reindex [CompactSpace H] (hK : IsOpen (K : Set L)) :
    Continuous fun p : H × RP I K => reindex I K H p.1 p.2 := by
  let A : I → Set L := fun _ => K
  rw [RestrictedProduct.continuous_dom_prod_left (R := fun _ : I => L)
    (A := A) (fun _ => hK)]
  intro S hS
  let bad := ⋃ j ∈ Sᶜ, Set.range (fun h : H => h • j)
  have hbad : bad.Finite := by
    have hc : Sᶜ.Finite := mem_cofinite.mp (le_principal_iff.mp hS)
    refine hc.biUnion fun j _ => ?_
    exact (isCompact_range (continuous_id.smul (continuous_const (y := j)) :
      Continuous fun h : H => h • j)).finite_of_discrete
  have ht : cofinite ≤ 𝓟 badᶜ := le_principal_iff.mpr hbad.compl_mem_cofinite
  have hgood (i : I) (hi : i ∈ badᶜ) (h : H) : h⁻¹ • i ∈ S := by
    by_contra hn
    exact hi (Set.mem_iUnion₂.mpr ⟨h⁻¹ • i, hn, h, smul_inv_smul h i⟩)
  let F : H × (Πʳ i : I, [L, A i]_[𝓟 S]) → (Πʳ i : I, [L, A i]_[𝓟 badᶜ]) :=
    fun p => ⟨fun i => p.2 (p.1⁻¹ • i), fun i hi => p.2.2 (hgood i hi p.1)⟩
  have hF : Continuous F := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr fun i => ?_
    have hf : Continuous (fun p : H × (Πʳ i : I, [L, A i]_[𝓟 S]) => (p.2 : I → L)) :=
      RestrictedProduct.continuous_coe.comp continuous_snd
    exact continuous_variable_eval I
      (f := fun p : H × (Πʳ i : I, [L, A i]_[𝓟 S]) => (p.2 : I → L))
      (i := fun p => p.1⁻¹ • i) hf (continuous_fst.inv.smul (continuous_const (y := i)))
  exact (RestrictedProduct.continuous_inclusion (R := fun _ : I => L)
    (A := A) ht).comp hF

theorem rh_isTopologicalGroup [IsTopologicalGroup L] [CompactSpace H]
    (hK : IsOpen (K : Set L)) : IsTopologicalGroup (RH I K H) := by
  let := rp_isTopologicalGroup I K hK
  exact sd_isTopologicalGroup (reindex I K H) (continuous_reindex I K H hK)

end K2046

namespace K2046

variable (I : Type) {L : Type} [Group L] (K : Subgroup L)
    (H : Type) [Group H] [MulAction H I]

/-- Passing to the quotient by the compact open subgroup forgets the
permutation component and records the left coset in each coordinate. -/
theorem coset_rhStab (x y : RH I K H) :
    x⁻¹ * y ∈ rhStab I K H ↔ ∀ i, (x.left i)⁻¹ * y.left i ∈ K := by
  change (∀ i, (x.left ((x.right⁻¹)⁻¹ • i))⁻¹ * y.left ((x.right⁻¹)⁻¹ • i) ∈ K) ↔ _
  rw [inv_inv]
  constructor
  · intro h i
    simpa only [smul_inv_smul] using h (x.right⁻¹ • i)
  · exact fun h i => h (x.right • i)

end K2046
namespace K2046

open Filter

variable (I : Type) {L : Type} [Group L] (K : Subgroup L)
    (H : Type) [Group H] [MulAction H I] (W : Subgroup L)

/-- Elements of the restricted product which are W-valued and finitely supported. -/
def rpE : Subgroup (RP I K) where
  carrier := {e | (∀ i, e i ∈ W) ∧ ∀ᶠ i in cofinite, e i = 1}
  one_mem' := ⟨fun _ => W.one_mem, .of_forall fun _ => rfl⟩
  mul_mem' {e f} he hf := by
    refine ⟨fun i => W.mul_mem (he.1 i) (hf.1 i), ?_⟩
    filter_upwards [he.2, hf.2] with i hei hfi
    change e i * f i = 1
    rw [hei, hfi, mul_one]
  inv_mem' {e} he := by
    refine ⟨fun i => W.inv_mem (he.1 i), ?_⟩
    filter_upwards [he.2] with i hei
    change (e i)⁻¹ = 1
    rw [hei, inv_one]

theorem mem_rpE {e : RP I K} : e ∈ rpE I K W ↔
    (∀ i, e i ∈ W) ∧ ∀ᶠ i in cofinite, e i = 1 := Iff.rfl

theorem rpE_reindex (h : H) {e : RP I K} (he : e ∈ rpE I K W) :
    reindex I K H h e ∈ rpE I K W :=
  ⟨fun i => he.1 (h⁻¹ • i),
    (MulAction.toPerm h⁻¹ : Equiv.Perm I).injective.tendsto_cofinite he.2⟩

theorem rpE_decomp (hw : ∀ g : L, ∃! w : W, w.val⁻¹ * g ∈ K) (r : RP I K) :
    ∃! e : rpE I K W, ∀ i, (e.val i)⁻¹ * r i ∈ K := by
  choose w hw_mem hw_unique using fun i =>
    show ∃ w : W, w.val⁻¹ * r i ∈ K ∧ ∀ v : W, v.val⁻¹ * r i ∈ K → v = w from hw (r i)
  have hs : ∀ᶠ i in cofinite, (w i).val = 1 := by
    filter_upwards [r.2] with i hi
    have hz : (1 : W) = w i := hw_unique i 1 (by
      change (1 : L)⁻¹ * r i ∈ K
      rw [inv_one, one_mul]
      exact hi)
    rw [← hz]
    rfl
  let e : RP I K := ⟨fun i => (w i).val, hs.mono fun i hi => by
    change (w i).val ∈ K
    rw [hi]
    exact K.one_mem⟩
  refine ⟨⟨e, fun i => (w i).2, hs⟩, hw_mem, ?_⟩
  intro f hf
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro i
  exact congrArg Subtype.val (hw_unique i ⟨f.val i, f.property.1 i⟩ (hf i))

end K2046

/-! Single-coordinate subgroups generate a dense subgroup of the restricted product. -/

namespace K2046

open Filter Topology
open scoped RestrictedProduct Classical

variable (I : Type) {L : Type} [Group L] (K : Subgroup L)

/-- All entries lie in P. The restriction at almost every index is still K. -/
def rpBand (P : Subgroup L) : Subgroup (RP I K) where
  carrier := {r | ∀ i, r i ∈ P}
  one_mem' _ := P.one_mem
  mul_mem' {_a _b} ha hb i := P.mul_mem (ha i) (hb i)
  inv_mem' {_a} ha i := P.inv_mem (ha i)

def rpSlot (i : I) : L →* RP I K where
  toFun a := ⟨fun j => if j = i then a else 1, by
    filter_upwards [eventually_cofinite_ne i] with j hj
    simp [hj]⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro j
    change (if j = i then (1 : L) else 1) = 1
    simp
  map_mul' a b := by
    apply RestrictedProduct.ext
    intro j
    change (if j = i then a * b else 1) =
      (if j = i then a else 1) * (if j = i then b else 1)
    split <;> simp_all

theorem rpSlot_apply (i : I) (a : L) (j : I) :
    rpSlot I K i a j = if j = i then a else 1 := rfl

theorem rpSlot_le (P : Subgroup L) (i : I) :
    P.map (rpSlot I K i) ≤ rpBand I K P := by
  rintro _ ⟨a, ha, rfl⟩ j
  rw [rpSlot_apply]
  split
  · exact ha
  · exact P.one_mem

theorem rpSlot_comm (P : Subgroup L) (i j : I) (hne : i ≠ j) :
    ∀ a ∈ P.map (rpSlot I K i), ∀ b ∈ P.map (rpSlot I K j), Commute a b := by
  rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
  apply RestrictedProduct.ext
  intro k
  change (rpSlot I K i a k) * (rpSlot I K j b k) =
    (rpSlot I K j b k) * (rpSlot I K i a k)
  by_cases h : k = i
  · subst k
    simp [rpSlot_apply, hne]
  · simp [rpSlot_apply, h]

def rpTrunc (r : RP I K) (s : Finset I) : RP I K :=
  ⟨fun i => if i ∈ s then r i else 1, by
    filter_upwards [s.eventually_cofinite_notMem] with i hi
    simp [hi]⟩

theorem rpTrunc_apply (r : RP I K) (s : Finset I) (i : I) :
    rpTrunc I K r s i = if i ∈ s then r i else 1 := rfl

theorem rpTrunc_mem (P : Subgroup L) (N : Subgroup (RP I K))
    (hle : ∀ i, P.map (rpSlot I K i) ≤ N) {r : RP I K} (hr : r ∈ rpBand I K P)
    (s : Finset I) : rpTrunc I K r s ∈ N := by
  induction s using Finset.induction_on with
  | empty =>
    have h : rpTrunc I K r ∅ = 1 := by
      apply RestrictedProduct.ext
      intro i
      simp [rpTrunc_apply]
    rw [h]
    exact N.one_mem
  | @insert i s hi ih =>
    have h : rpTrunc I K r (insert i s) = rpSlot I K i (r i) * rpTrunc I K r s := by
      apply RestrictedProduct.ext
      intro j
      change rpTrunc I K r (insert i s) j =
        rpSlot I K i (r i) j * rpTrunc I K r s j
      by_cases hji : j = i
      · subst j
        simp [rpTrunc_apply, rpSlot_apply, hi]
      · simp [rpTrunc_apply, rpSlot_apply, hji]
    rw [h]
    exact N.mul_mem (hle i ⟨r i, hr i, rfl⟩) ih

variable [TopologicalSpace L]

theorem continuous_rpSlot (i : I) : Continuous (rpSlot I K i) := by
  let S : Set I := {i}ᶜ
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr (Set.finite_singleton i).compl_mem_cofinite
  let f : L → (Πʳ _j : I, [L, K]_[𝓟 S]) := fun a =>
    ⟨fun j => if j = i then a else 1, by
      intro j hj
      have h : j ≠ i := hj
      simp [h]⟩
  have hf : Continuous f := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr fun j => ?_
    change Continuous fun a : L => if j = i then a else 1
    split
    · exact continuous_id
    · exact continuous_const
  exact (RestrictedProduct.continuous_inclusion (R := fun _ : I => L)
    (A := fun _ => (K : Set L)) hS).comp hf

theorem tendsto_rpTrunc (r : RP I K) :
    Tendsto (rpTrunc I K r) atTop (𝓝 r) := by
  let S : Set I := {i | r i ∈ K}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr r.2
  let r' : Πʳ _i : I, [L, K]_[𝓟 S] := ⟨r.1, fun _ hi => hi⟩
  let f : Finset I → (Πʳ _i : I, [L, K]_[𝓟 S]) := fun s =>
    ⟨fun i => if i ∈ s then r i else 1, by
      intro i hi
      change (if i ∈ s then r i else (1 : L)) ∈ K
      split
      · exact hi
      · exact K.one_mem⟩
  have hf : Tendsto f atTop (𝓝 r') := by
    refine RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff.mpr ?_
    refine tendsto_pi_nhds.mpr fun i => ?_
    change Tendsto (fun s : Finset I => if i ∈ s then r i else 1) atTop (𝓝 (r i))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    rw [ite_eq_left (Finset.singleton_subset_iff.mp hs)]
  exact ((RestrictedProduct.continuous_inclusion (R := fun _ : I => L)
    (A := fun _ => (K : Set L)) hS).tendsto r').comp hf

theorem rpSlot_dense (P : Subgroup L) (N : Subgroup (RP I K)) (hN : IsClosed (N : Set (RP I K)))
    (hle : ∀ i, P.map (rpSlot I K i) ≤ N) : rpBand I K P ≤ N := by
  intro r hr
  exact hN.mem_of_tendsto (tendsto_rpTrunc I K r)
    (.of_forall (rpTrunc_mem I K P N hle hr))

end K2046

namespace K2046

open Filter

variable (I : Type) {L : Type} [Group L] (K : Subgroup L)
    (H : Type) [Group H] [MulAction H I] {Y : Type} [MulAction L Y]

theorem rh_realize (J : Finset I) (f : I → L) :
    ∃ g : RH I K H, ∀ x : I → Y, ∀ i ∈ J, (g • x) i = f i • x i := by
  classical
  let r : RP I K := ⟨fun i => if i ∈ J then f i else 1, by
    filter_upwards [J.eventually_cofinite_notMem] with i hi
    simp [hi]⟩
  refine ⟨⟨r, 1⟩, ?_⟩
  intro x i hi
  change (if i ∈ J then f i else 1) • x ((1 : H)⁻¹ • i) = f i • x i
  simp [hi]

end K2046

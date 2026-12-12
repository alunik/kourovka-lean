import Kourovka886.Basic

/-! The compact normal subgroups have dense union in the topologically perfect case. -/

open Set Topology
open scoped Pointwise commutatorElement

namespace Charin

variable {G : Type*} [Group G]

/-- Any finite quotient of any subgroup is nilpotent. Only finitely many lifts are needed. -/
private theorem nil_finite_image (ln : LocalNil G) (V : Subgroup G)
    {Q : Type*} [Group Q] [Finite Q] (q : V →* Q) (hq : Function.Surjective q) :
    Group.IsNilpotent Q := by
  choose s hs using hq
  let S : Set G := Set.range (fun x : Q => (s x : G))
  let H := Subgroup.closure S
  have hle : H ≤ V := by
    change Subgroup.closure S ≤ V
    rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact (s x).property
  have : Group.IsNilpotent H :=
    ln H ((Subgroup.fg_iff H).mpr ⟨S, rfl, Set.finite_range _⟩)
  apply Group.nilpotent_of_surjective (q.comp (Subgroup.inclusion hle))
  intro x
  have hx : (s x : G) ∈ H := Subgroup.subset_closure (show (s x : G) ∈ S from ⟨x, rfl⟩)
  exact ⟨⟨_, hx⟩, hs x⟩

/-- A nonidentity central element of the faithful action on the cosets of B
moves the base coset. -/
private theorem central_lift (B : Subgroup G) (a : G) (ha : a ∉ B)
    (hn : Group.IsNilpotent (G ⧸ B.normalCore)) :
    ∃ z : G, z ∉ B ∧ ∀ v : G, ⁅z, v⁆ ∈ B.normalCore := by
  let q := QuotientGroup.mk' B.normalCore
  have : Nontrivial (G ⧸ B.normalCore) := by
    refine ⟨q a, 1, fun h => ha (B.normalCore_le ?_)⟩
    exact (QuotientGroup.eq_one_iff a).mp h
  have hcen := Group.IsNilpotent.center_ne_bot (G ⧸ B.normalCore)
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hcen
  obtain ⟨z, hz⟩ : ∃ z : G, q z = c.val := QuotientGroup.mk_surjective c.val
  have hzc : ∀ v : G, ⁅z,v⁆ ∈ B.normalCore := by
    intro v
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅z,v⁆ = 1
    rw [map_commutatorElement, hz, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp c.property (q v)).symm
  refine ⟨z, ?_, hzc⟩
  intro h
  have hzB : z ∈ B.normalCore := by
    intro v
    have hv : ⁅v,z⁆ ∈ B := by
      rw [← commutatorElement_inv]
      exact B.inv_mem (B.normalCore_le (hzc v))
    simpa [commutatorElement_def] using B.mul_mem hv h
  apply hc
  apply Subtype.ext
  exact hz.symm.trans ((QuotientGroup.eq_one_iff z).mpr hzB)

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [T2Space G] in
/-- A central lift simultaneously solves all the commutator conditions inside V. -/
private theorem finite_action_lift (ln : LocalNil G) (U V : Subgroup G)
    (ho : IsOpen (U : Set G)) (hv : IsCompact (V : Set G))
    (hle : U ≤ V) (a : G) (hav : a ∈ V) (ha : a ∉ U) :
    ∃ z : G, z ∈ Subgroup.normalizer (U : Set G) ∧ z ∉ U ∧
      ∀ v ∈ V, ∀ w ∈ V, w * ⁅z,v⁆ * w⁻¹ ∈ U := by
  let B := U.subgroupOf V
  have : CompactSpace V := isCompact_iff_compactSpace.mp hv
  have : Finite (V ⧸ B) :=
    B.quotient_finite_of_isOpen (Subgroup.subgroupOf_isOpen V U ho)
  have : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn := nil_finite_image ln V (QuotientGroup.mk' B.normalCore)
    QuotientGroup.mk_surjective
  obtain ⟨z,hz,hzc⟩ := central_lift B ⟨a,hav⟩ ha hn
  refine ⟨z.val, ?_, hz, fun v hv' w hw => hzc ⟨v,hv'⟩ ⟨w,hw⟩⟩
  apply Subgroup.mem_normalizer_iff'.mpr
  intro y
  have hzv := z.property
  have hzy : y ∈ V → ⁅z.val,y⁆ ∈ U := fun hy => B.normalCore_le (hzc ⟨y,hy⟩)
  constructor
  · intro hy
    have hyV : y ∈ V := (V.mul_mem_cancel_right hzv).mp (hle hy)
    simpa [commutatorElement_def, mul_assoc] using U.mul_mem (hzy hyV) hy
  · intro hy
    have hyV : y ∈ V := (V.mul_mem_cancel_left hzv).mp (hle hy)
    have hcy : ⁅y,z.val⁆ ∈ U := by
      rw [← commutatorElement_inv]
      exact U.inv_mem (hzy hyV)
    simpa [commutatorElement_def, mul_assoc] using U.mul_mem hcy hy

omit [IsTopologicalGroup G] in
/-- No compact subgroup can contain all commutators in the perfect case. -/
private theorem comm_outside (nc : ¬ IsCompact (Set.univ : Set G)) (pf : Perf G)
    (U : Subgroup G) (hU : IsCompact (U : Set G)) : ∃ x y : G, ⁅x,y⁆ ∉ U := by
  by_contra! h
  have hle : commutator G ≤ U := Subgroup.commutator_le.mpr (fun x _ y _ => h x y)
  apply nc
  exact hU.of_isClosed_subset isClosed_univ (fun x _ => closure_minimal hle hU.isClosed (pf x))

omit [T2Space G] in
/-- The conjugacy orbit of an element modulo a normal open subgroup cannot be
finite without being a singleton. -/
private theorem finite_orbit_central (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    (B : Subgroup G) [B.Normal] (ho : IsOpen (B : Set G))
    (x y : G) (hf : (Set.range fun g : G => QuotientGroup.mk' B (g * y * g⁻¹)).Finite) :
    ⁅x,y⁆ ∈ B := by
  classical
  let q := QuotientGroup.mk' B
  let C := (Subgroup.centralizer {q y}).comap q
  have hBC : B ≤ C := by
    intro b hb
    change q b ∈ Subgroup.centralizer {q y}
    have hbq : q b = 1 := (QuotientGroup.eq_one_iff _).mpr hb
    rw [hbq]
    exact Subgroup.one_mem _
  have hCo : IsOpen (C : Set G) :=
    C.isOpen_of_mem_nhds (Filter.mem_of_superset (ho.mem_nhds B.one_mem) hBC)
  by_cases ht : C = ⊤
  · have hx : x ∈ C := ht.symm ▸ Subgroup.mem_top x
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅x,y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_centralizer_singleton_iff.mp hx
  have hC := sm C (C.isClosed_of_isOpen hCo) ht
  let f : G → G ⧸ B := fun g => q (g * y * g⁻¹)
  let S := Function.invFun f '' Set.range f
  have hS : S.Finite := hf.image (Function.invFun f)
  exfalso
  apply nc
  apply (hS.isCompact.mul hC).of_isClosed_subset isClosed_univ
  intro g _
  let a := Function.invFun f (f g)
  have he : f a = f g := Function.invFun_eq ⟨g, rfl⟩
  have hmem : a⁻¹ * g ∈ C := by
    change q (a⁻¹ * g) ∈ Subgroup.centralizer {q y}
    rw [Subgroup.mem_centralizer_singleton_iff, map_mul, map_inv]
    change q (a * y * a⁻¹) = q (g * y * g⁻¹) at he
    simp only [map_mul, map_inv] at he
    calc
      _ = (q a)⁻¹ * (q g * q y * (q g)⁻¹) * q g := by group
      _ = _ := by rw [← he]; group
  exact ⟨a, ⟨f g, ⟨g,rfl⟩, rfl⟩, _, hmem, mul_inv_cancel_left a g⟩

/-- Every compact open subgroup is contained in a nonnormal compact open subgroup. -/
private theorem cofinal_nonnormal (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    (ex : Exhaust G) (pf : Perf G) (B : Subgroup G)
    (ho : IsOpen (B : Set G)) (hc : IsCompact (B : Set G)) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ B ≤ U ∧ ¬ U.Normal := by
  by_cases hn : B.Normal
  · obtain ⟨x,y,hxy⟩ := comm_outside nc pf B hc
    obtain ⟨V,hoV,hcV,hV⟩ := ex (insert y (B : Set G)) (hc.insert y)
    refine ⟨V, hoV, hcV, fun b hb => hV (Or.inr hb), fun hnV => hxy ?_⟩
    apply finite_orbit_central sm nc B ho x y
    have : DiscreteTopology (G ⧸ B) := QuotientGroup.discreteTopology ho
    have hq : Continuous (QuotientGroup.mk' B) := QuotientGroup.continuous_mk
    apply (hcV.image hq).finite_of_discrete.subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_, hnV.conj_mem y (hV (Or.inl rfl)) g, rfl⟩
  · exact ⟨B,ho,hc,le_rfl,hn⟩

/-- Compactness of the normalizer outside U turns the finite lifts into one
global lift, central modulo the normal core of U. -/
private theorem simultaneous_lift (ln : LocalNil G) (sm : Small G)
    (nc : ¬ IsCompact (Set.univ : Set G)) (ex : Exhaust G) (pf : Perf G)
    (U : Subgroup G) (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G))
    (hn : ¬ U.Normal) : ∃ z : G, z ∉ U ∧ ∀ v : G, ⁅z,v⁆ ∈ U.normalCore := by
  let N := Subgroup.normalizer (U : Set G)
  have hNo : IsOpen (N : Set G) :=
    N.isOpen_of_mem_nhds (Filter.mem_of_superset (ho.mem_nhds U.one_mem) Subgroup.le_normalizer)
  have hNt : N ≠ ⊤ := fun h => hn (Subgroup.normalizer_eq_top_iff.mp h)
  have hD : IsCompact ((N : Set G) \ (U : Set G)) :=
    (sm N (N.isClosed_of_isOpen hNo) hNt).diff ho
  obtain ⟨a, ha⟩ : ∃ a : G, a ∉ U := by
    obtain ⟨x,y,hxy⟩ := comm_outside nc pf U hc
    exact ⟨_,hxy⟩
  let T : G × G → Set G := fun p => {z | p.2 * ⁅z,p.1⁆ * p.2⁻¹ ∈ U}
  have ht : ∀ p, IsClosed (T p) := by
    intro p
    exact hc.isClosed.preimage
      (show Continuous (fun z : G => p.2 * ⁅z,p.1⁆ * p.2⁻¹) by
        simp only [commutatorElement_def]
        fun_prop)
  have hf : ∀ s : Finset (G × G),
      (((N : Set G) \ (U : Set G)) ∩ ⋂ p ∈ s, T p).Nonempty := by
    intro s
    have h1 := (s.finite_toSet.image Prod.fst).isCompact
    have h2 := (s.finite_toSet.image Prod.snd).isCompact
    obtain ⟨V,_,hv,hs⟩ := ex _ ((hc.insert a).union (h1.union h2))
    have hle : U ≤ V := fun _ h => hs (Or.inl (Or.inr h))
    have hav : a ∈ V := hs (Or.inl (Or.inl rfl))
    obtain ⟨z,hz,hzu,hzw⟩ := finite_action_lift ln U V ho hv hle a hav ha
    refine ⟨z, ⟨hz,hzu⟩, mem_iInter₂.mpr ?_⟩
    intro p hp
    exact hzw p.1 (hs (Or.inr (Or.inl ⟨p,hp,rfl⟩)))
      p.2 (hs (Or.inr (Or.inr ⟨p,hp,rfl⟩)))
  obtain ⟨z,hz,hzt⟩ := hD.inter_iInter_nonempty T ht hf
  exact ⟨z, hz.2, fun v w => mem_iInter.mp hzt (v,w)⟩

/-- Pull back the centre of the quotient by the normal core. -/
private theorem central_preimage (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    (pf : Perf G) (U : Subgroup G) (hc : IsCompact (U : Set G))
    (z : G) (hz : ∀ v : G, ⁅z,v⁆ ∈ U.normalCore) : z ∈ Rad G := by
  let q := QuotientGroup.mk' U.normalCore
  let K := (Subgroup.center (G ⧸ U.normalCore)).comap q
  have hK : ∀ x : G, x ∈ K ↔ ∀ v : G, ⁅x,v⁆ ∈ U.normalCore := by
    intro x
    change q x ∈ Subgroup.center _ ↔ _
    rw [Subgroup.mem_center_iff]
    constructor
    · intro hx v
      apply (QuotientGroup.eq_one_iff _).mp
      change q ⁅x,v⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (hx (q v)).symm
    · intro hx w
      obtain ⟨v,hv⟩ : ∃ v : G, q v = w := QuotientGroup.mk_surjective w
      have he : q ⁅x,v⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (hx v)
      rw [map_commutatorElement, hv, commutatorElement_eq_one_iff_mul_comm] at he
      exact he.symm
  have hclosed : IsClosed (K : Set G) := by
    have he : (K : Set G) = ⋂ v : G, {x : G | ⁅x,v⁆ ∈ U.normalCore} := by
      ext x
      rw [mem_iInter]
      exact hK x
    rw [he]
    apply isClosed_iInter
    intro v
    exact (U.normalCore_isClosed hc.isClosed).preimage
      (show Continuous (fun x : G => ⁅x,v⁆) by
        simp only [commutatorElement_def]
        fun_prop)
  have hproper : K ≠ ⊤ := by
    obtain ⟨x,y,hxy⟩ := comm_outside nc pf U hc
    intro ht
    exact hxy (U.normalCore_le ((hK x).mp (by rw [ht]; exact Subgroup.mem_top x) y))
  exact ⟨K, Subgroup.normal_comap q, sm K hclosed hproper, (hK z).mpr hz⟩

omit [T2Space G] in
/-- The product of two compact normal subgroups is compact and normal. -/
private def actionRad (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G where
  carrier := Rad G
  one_mem' := by
    refine ⟨⊥, inferInstance, ?_, Subgroup.one_mem _⟩
    simp
  inv_mem' := by
    rintro x ⟨K,hn,hc,hx⟩
    exact ⟨K,hn,hc,K.inv_mem hx⟩
  mul_mem' := by
    rintro x y ⟨K,hK,hc,hx⟩ ⟨L,hL,hd,hy⟩
    refine ⟨K ⊔ L, inferInstance, ?_, Subgroup.mul_mem_sup hx hy⟩
    rw [Subgroup.coe_mul_of_left_le_normalizer_right K L Subgroup.le_normalizer_of_normal]
    exact hc.mul hd

/-- In the perfect case the union of the compact normal subgroups is dense. -/
theorem rad_dense [LocallyCompactSpace G] (ln : LocalNil G) (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    (ex : Exhaust G) (pf : Perf G) : Dense (Rad G) := by
  let R := actionRad G
  have htop : R.topologicalClosure = ⊤ := by
    by_contra hne
    have hc := sm _ R.isClosed_topologicalClosure hne
    obtain ⟨B,hoB,hcB,hB⟩ := ex _ hc
    obtain ⟨U,ho,hc,hBU,hn⟩ := cofinal_nonnormal sm nc ex pf B hoB hcB
    obtain ⟨z,hzu,hz⟩ := simultaneous_lift ln sm nc ex pf U ho hc hn
    have hzr : z ∈ R := central_preimage sm nc pf U hc z hz
    exact hzu (hBU (hB (R.le_topologicalClosure hzr)))
  intro x
  change x ∈ R.topologicalClosure
  rw [htop]
  exact Subgroup.mem_top _

end Charin

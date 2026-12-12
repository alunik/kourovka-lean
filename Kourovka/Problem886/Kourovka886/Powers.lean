import Kourovka886.Basic

open Set Topology
open scoped Pointwise commutatorElement
namespace Charin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- In a nonabelian example a cyclic subgroup cannot be dense. -/
theorem cyclicBound (sm : Small G) (na : ¬ ∀ x y : G, x*y=y*x) (g : G) :
    IsCompact ((Subgroup.zpowers g).topologicalClosure : Set G) := by
  apply sm _ (Subgroup.isClosed_topologicalClosure _)
  intro h
  apply na
  intro x y
  let K := (Subgroup.zpowers g).topologicalClosure
  have hx : x ∈ K := (K.eq_top_iff'.mp h) x
  have hy : y ∈ K := (K.eq_top_iff'.mp h) y
  exact congrArg (fun z : K => (z : G))
    (IsMulCommutative.is_comm.comm (⟨x,hx⟩ : K) (⟨y,hy⟩ : K))

omit [T2Space G] in
private theorem denseComms {A B : Subgroup G}
    (hA : Dense (A : Set G)) (hB : Dense (B : Set G)) (hp : Perf G) :
    Dense (↑(⁅A,B⁆ : Subgroup G) : Set G) := by
  have h : commutator G ≤ ⁅A,B⁆.topologicalClosure := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    refine (hA.prod hB).induction
      (P := fun z : G × G => ⁅z.1,z.2⁆ ∈ ⁅A,B⁆.topologicalClosure) ?_ ?_ (x,y)
    · intro z hz
      exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hz.1 hz.2)
    · exact (Subgroup.isClosed_topologicalClosure _).preimage
        (show Continuous (fun z : G × G => ⁅z.1,z.2⁆) by
          simp only [commutatorElement_def]
          fun_prop)
  exact fun x => (Subgroup.topologicalClosure_minimal _ h
    (Subgroup.isClosed_topologicalClosure _)) (hp x)

private theorem finiteBoundOfNotPerf (sm : Small G) (na : ¬ ∀ x y : G, x*y=y*x)
    (hp : ¬ Perf G) (F : Finset G) :
    ∃ K : Subgroup G, commutator G ≤ K ∧ IsCompact (K : Set G) ∧ (↑F : Set G) ⊆ K := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨(commutator G).topologicalClosure, Subgroup.le_topologicalClosure _,
      sm _ (Subgroup.isClosed_topologicalClosure _) ?_, by simp⟩
    exact fun h => hp ((Subgroup.eq_top_iff' _).mp h)
  | @insert g F _ ih =>
    obtain ⟨K,hK,hkc,hF⟩ := ih
    have : K.Normal := Subgroup.Normal.of_commutator_le G hK
    let L := (Subgroup.zpowers g).topologicalClosure
    refine ⟨K ⊔ L, hK.trans le_sup_left, ?_, ?_⟩
    · rw [Subgroup.coe_mul_of_right_le_normalizer_left K L (by rw [K.normalizer_eq_top]; exact le_top)]
      exact hkc.mul (cyclicBound sm na g)
    · rw [Finset.coe_insert]
      exact insert_subset (show g ∈ K ⊔ L from
          (show L ≤ K ⊔ L from le_sup_right)
            (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)))
        (hF.trans (show (K : Set G) ⊆ ↑(K ⊔ L) from (show K ≤ K ⊔ L from le_sup_left)))

private theorem finiteBound (ln : LocalNil G) (sm : Small G) (na : ¬ ∀ x y : G, x*y=y*x)
    (F : Finset G) : ∃ K : Subgroup G, IsCompact (K : Set G) ∧ (↑F : Set G) ⊆ K := by
  let H := Subgroup.closure (F : Set G)
  by_cases h : H.topologicalClosure = ⊤
  · have hp : ¬ Perf G := by
      intro p
      have hd : ∀ n, Dense (H.lowerCentralSeries n : Set G) := by
        intro n
        induction n with
        | zero => exact (Subgroup.eq_top_iff' _).mp h
        | succ n ih => exact denseComms ih ((Subgroup.eq_top_iff' _).mp h) p
      have hfg : H.FG := H.fg_iff.mpr ⟨_, rfl, F.finite_toSet⟩
      obtain ⟨n,hn⟩ := H.isNilpotent_iff_lowerCentralSeries.mp (ln H hfg)
      have hbot := hd n
      rw [hn, Subgroup.coe_bot] at hbot
      have he : ∀ x : G, x = 1 := fun x => by
        have hx := hbot x
        rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at hx
      exact na fun x y => by rw [he x, he y]
    obtain ⟨K,_,hc,hi⟩ := finiteBoundOfNotPerf sm na hp F
    exact ⟨K,hc,hi⟩
  · exact ⟨_, sm _ H.isClosed_topologicalClosure h, fun _ hx =>
      H.le_topologicalClosure (Subgroup.subset_closure hx)⟩

/-- The compact open subgroups are cofinal among compact subsets. -/
theorem compactExhaust [LocallyCompactSpace G] (ln : LocalNil G) (sm : Small G)
    (na : ¬ ∀ x y : G, x*y=y*x) : Exhaust G := by
  intro S hS
  obtain ⟨R,hR,hr⟩ := exists_compact_mem_nhds (1 : G)
  let A := R ∪ S
  let V := A ∪ A⁻¹
  have hA : IsCompact A := hR.union hS
  have hV : IsCompact V := hA.union hA.inv
  have hn : V ∈ 𝓝 (1 : G) := Filter.mem_of_superset hr fun _ hx => Or.inl (Or.inl hx)
  have hi : (1 : G) ∈ interior V := mem_interior_iff_mem_nhds.mpr hn
  have hs : ∀ y ∈ V, y⁻¹ ∈ V := by
    intro y hy
    rcases hy with hy | hy
    · exact Or.inr (inv_mem_inv.mpr hy)
    · exact Or.inl (mem_inv.mp hy)
  obtain ⟨F,hF⟩ := (hV.mul hV).elim_finite_subcover
    (fun g : G => (fun y => g*y) '' interior V)
    (fun g => isOpenMap_mul_left g _ isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,1,hi,mul_one _⟩)
  obtain ⟨K,hK,hFK⟩ := finiteBound ln sm na F
  have hvv : V * V ⊆ (K : Set G) * V := by
    intro z hz
    obtain ⟨f,hf⟩ := mem_iUnion.mp (hF hz)
    obtain ⟨hf',w,hw,rfl⟩ := mem_iUnion.mp hf
    exact mem_mul.mpr ⟨f,hFK hf',w,interior_subset hw,rfl⟩
  have hstep : ∀ x ∈ (K : Set G) * V, ∀ y ∈ V, x*y ∈ (K : Set G) * V := by
    intro x hx y hy
    obtain ⟨k,hk,v,hv,rfl⟩ := mem_mul.mp hx
    obtain ⟨l,hl,w,hw,e⟩ := mem_mul.mp (hvv (mem_mul.mpr ⟨v,hv,y,hy,rfl⟩))
    exact mem_mul.mpr ⟨k*l,K.mul_mem hk hl,w,hw,by rw [mul_assoc, e, mul_assoc]⟩
  let U := Subgroup.closure V
  have hu : IsOpen (U : Set G) := U.isOpen_of_mem_nhds
    (Filter.mem_of_superset hn (show V ⊆ (U : Set G) from Subgroup.subset_closure))
  refine ⟨U,hu,(hK.mul hV).of_isClosed_subset (U.isClosed_of_isOpen hu) ?_,
    fun _ hx => Subgroup.subset_closure (Or.inl (Or.inr hx) : _ ∈ V)⟩
  intro x hx
  exact Subgroup.closure_induction_right (s := V) (p := fun z _ => z ∈ (K : Set G) * V)
    (mem_mul.mpr ⟨1,K.one_mem,1,interior_subset hi,one_mul _⟩)
    (fun z _ y hy hz => hstep z hz y hy)
    (fun z _ y hy hz => hstep z hz _ (hs y hy)) hx

end Charin

namespace Charin

variable {Q : Type*} [CommGroup Q]

/-- A failure of divisibility gives a nonzero character to a finite group. -/
theorem ontoPrimePower (p : ℕ) (hp : p.Prime)
    (h : ∀ f : Q →* Multiplicative (ZMod p), ∀ x, f x = 1) :
    Function.Surjective (fun x : Q => x ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := (powMonoidHom p : Q →* Q).range
  let π := QuotientGroup.mk' K
  have hk : ∀ x : Q ⧸ K, x ^ p = 1 := by
    refine QuotientGroup.forall_mk.mpr ?_
    intro z
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨z, rfl⟩
  let : Module (ZMod p) (Additive (Q ⧸ K)) :=
    AddCommGroup.zmodModule (n := p) (fun x => show x.toMul ^ p = 1 from hk _)
  intro x
  change x ∈ K
  apply (QuotientGroup.eq_one_iff _).mp
  change Additive.ofMul (π x) = 0
  by_contra hne
  have hproj : Module.Projective (ZMod p) (Additive (Q ⧸ K)) := inferInstance
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (V := Additive (Q ⧸ K))
    (ZMod p) (x := Additive.ofMul (π x)) hne
  let ψ : (Q ⧸ K) →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom
  have hz : f (Additive.ofMul (π x)) = 0 := h (ψ.comp π) x
  exact one_ne_zero (hf.symm.trans hz)

/-- A chain of roots of an element of order p is injective. -/
theorem rootChain (a : Q) (p : ℕ) (hne : a ≠ 1) (ha : a^p = 1)
    (hs : Function.Surjective (fun x : Q => x ^ p)) :
    ∃ d : ℕ → Q, Function.Injective d ∧ ∀ n, d (n+1) ^ p = d n := by
  choose r hr using hs
  let d : ℕ → Q := fun n => r^[n] a
  have he : ∀ n, d (n+1) ^ p = d n := by
    intro n
    unfold d
    rw [Function.iterate_succ_apply']
    exact hr _
  have hd : ∀ n, d n ^ (p^n) = a := by
    intro n
    induction n with
    | zero => simp [d]
    | succ n ih => rw [Nat.pow_succ', pow_mul, he, ih]
  have hlt : ∀ i j, i < j → d i ≠ d j := by
    intro i j hij e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hij)
    have h := hd (i + 1 + k)
    rw [← e, pow_add, pow_mul, pow_succ, pow_mul, hd, ha, one_pow] at h
    exact hne h.symm
  refine ⟨d,?_,he⟩
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hlt i j hij h).elim
  · exact hij
  · exact (hlt j i hij h.symm).elim

end Charin

namespace Charin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable {Q : Type*} [Group Q]

omit [T2Space G] in
theorem compactFibre (q : G →* Q) (hk : IsCompact (q.ker : Set G)) (x : G) :
    IsCompact {g : G | q g = q x} := by
  have he : {g : G | q g = q x} = (fun y => x * y) '' (q.ker : Set G) := by
    ext g
    constructor
    · intro hg
      change q g = q x at hg
      refine ⟨x⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      change q (x⁻¹ * g) = 1
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    · rintro ⟨y,hy,rfl⟩
      change q y = 1 at hy
      change q (x * y) = q x
      rw [map_mul, hy, mul_one]
  rw [he]
  exact hk.image (continuous_const.mul continuous_id)

omit [T2Space G] in
theorem finiteMapTrivial {M : Type*} [Group M] [Finite M]
    (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    (f : G →* M) (hcl : IsClosed (f.ker : Set G)) (x : G) : f x = 1 := by
  by_contra h
  have hk := sm _ hcl (fun he => h ((f.ker.eq_top_iff'.mp he) x))
  have hc : IsCompact (⋃ y ∈ Set.range f, {z : G | f z = y}) := by
    refine (Set.toFinite _).isCompact_biUnion ?_
    rintro _ ⟨y,rfl⟩
    exact compactFibre f hk y
  apply nc
  exact hc.of_isClosed_subset isClosed_univ fun z _ =>
    mem_iUnion.mpr ⟨f z, mem_iUnion.mpr ⟨⟨z,rfl⟩, rfl⟩⟩

variable [TopologicalSpace Q] [DiscreteTopology Q]

/-- In a discrete quotient by a compact kernel, the presence of a chain of
successive p-th roots with distinct images forces commutativity upstairs. -/
theorem centralLifts (sm : Small G) (q : G →* Q) (hc : Continuous q)
    (hs : Function.Surjective q) (hk : IsCompact (q.ker : Set G))
    (p : ℕ) (d : ℕ → Q) (hd : Function.Injective d) (he : ∀ n, d (n+1) ^ p = d n) :
    ∀ x y : G, x*y=y*x := by
  have htop : ∀ (B : Subgroup G), IsClosed (B : Set G) →
      ∀ j : ℕ, (∀ n : ℕ, d (j + n) ∈ q '' (B : Set G)) → B = ⊤ := by
    intro B hB j hi
    by_contra hn
    have hf := ((sm B hB hn).image hc).finite_of_discrete
    have hj : Function.Injective (fun n : ℕ => d (j + n)) :=
      fun _ _ e => Nat.add_left_cancel (hd e)
    apply (Set.infinite_range_of_injective hj)
    exact hf.subset (by rintro _ ⟨n,rfl⟩; exact hi n)
  have hz : ∀ j, d j ∈ q '' (Subgroup.center G : Set G) := by
    intro j
    let T : ℕ → Set G := fun n =>
      (fun g : G => g ^ (p ^ n)) '' {g | q g = d (j+n)}
    have ht : ∀ n, IsCompact (T n) := by
      intro n
      refine IsCompact.image ?_ (continuous_id.pow _)
      obtain ⟨x,hx⟩ := hs (d (j+n))
      rw [← hx]
      exact compactFibre q hk x
    have htne : ∀ n, (T n).Nonempty := by
      intro n
      obtain ⟨x,hx⟩ := hs (d (j+n))
      exact ⟨_,x,hx,rfl⟩
    have htd : ∀ n, T (n+1) ⊆ T n := by
      intro n
      rintro _ ⟨x,hx,rfl⟩
      change q x = d (j + (n+1)) at hx
      refine ⟨x^p, ?_, ?_⟩
      · change q (x ^ p) = d (j+n)
        rw [map_pow, hx, ← Nat.add_assoc, he]
      · change (x ^ p) ^ (p ^ n) = x ^ (p ^ (n+1))
        rw [Nat.pow_succ', pow_mul]
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T htd htne (ht 0) (fun n => (ht n).isClosed)
    have hxq : q x = d j := by
      obtain ⟨y,hy,e⟩ := mem_iInter.mp hx 0
      change q y = d (j+0) at hy
      change y ^ (p^0) = x at e
      simpa [← e] using hy
    refine ⟨x,?_,hxq⟩
    have hcx : Subgroup.centralizer ({x} : Set G) = ⊤ := by
      refine htop _ (Set.isClosed_centralizer _) j ?_
      intro n
      obtain ⟨y,hy,e⟩ := mem_iInter.mp hx n
      refine ⟨y,Subgroup.mem_centralizer_singleton_iff.mpr ?_,hy⟩
      rw [← e]
      exact Commute.self_pow _ _
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subgroup.mem_centralizer_singleton_iff.mp ((Subgroup.eq_top_iff' _).mp hcx y)
  have hzcl : IsClosed (Subgroup.center G : Set G) := by
    rw [← Subgroup.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hcenter := htop _ hzcl 0 (fun n => by simpa using hz n)
  exact fun x y => Subgroup.mem_center_iff.mp ((Subgroup.eq_top_iff' _).mp hcenter y) x

end Charin

namespace Charin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private theorem noAbelianDiscrete {Q : Type*} [CommGroup Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (sm : Small G)
    (nc : ¬ IsCompact (Set.univ : Set G)) (na : ¬ ∀ x y : G, x*y=y*x)
    (q : G →* Q) (hc : Continuous q) (hs : Function.Surjective q)
    (hk : IsCompact (q.ker : Set G)) : False := by
  have ht : ∃ g, q g ≠ 1 := by
    by_contra! h
    exact nc (hk.of_isClosed_subset isClosed_univ fun x _ => h x)
  obtain ⟨g,hg⟩ := ht
  have hf : IsOfFinOrder (q g) := by
    apply finite_zpowers.mp
    apply Set.finite_coe_iff.mpr
    apply ((cyclicBound sm na g).image hc).finite_of_discrete.subset
    intro y hy
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨g^k,Subgroup.le_topologicalClosure _
      (Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩),map_zpow q g k⟩
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show orderOf (q g) ≠ 1 from
    fun h => hg (orderOf_eq_one_iff.mp h))
  let a := (q g) ^ (orderOf (q g) / p)
  have ha : orderOf a = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have hne : a ≠ 1 := fun h => hp.ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr h))
  have hap : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hon : Function.Surjective (fun x : Q => x ^ p) := by
    refine ontoPrimePower p hp ?_
    have : Fact p.Prime := ⟨hp⟩
    intro f x
    obtain ⟨y,rfl⟩ := hs x
    exact finiteMapTrivial sm nc (f.comp q)
      ((isClosed_discrete (f.ker : Set Q)).preimage hc) y
  obtain ⟨d,hd,he⟩ := rootChain a p hne hap hon
  exact na (centralLifts sm q hc hs hk p d hd he)

/-- Compact open exhaustion and topological perfectness of a counterexample. -/
theorem reduction [LocallyCompactSpace G] (ln : LocalNil G) (sm : Small G)
    (nc : ¬ IsCompact (Set.univ : Set G)) (na : ¬ ∀ x y : G, x*y=y*x) :
    Exhaust G ∧ Perf G := by
  have ex := compactExhaust ln sm na
  refine ⟨ex,?_⟩
  by_contra hp
  let D := (commutator G).topologicalClosure
  have hd : IsCompact (D : Set G) :=
    sm D (Subgroup.isClosed_topologicalClosure _) (fun e => hp (D.eq_top_iff'.mp e))
  obtain ⟨V,huV,hkv,hDV⟩ := ex D hd
  have hv : commutator G ≤ V := (Subgroup.le_topologicalClosure _).trans hDV
  have : V.Normal := Subgroup.Normal.of_commutator_le G hv
  have : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology huV
  have hcomm : IsMulCommutative (G ⧸ V) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hv
  let : CommGroup (G ⧸ V) := { (inferInstance : Group (G ⧸ V)) with
    mul_comm := hcomm.is_comm.comm }
  refine noAbelianDiscrete sm nc na (QuotientGroup.mk' V)
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective V) ?_
  rw [QuotientGroup.ker_mk']
  exact hkv

end Charin

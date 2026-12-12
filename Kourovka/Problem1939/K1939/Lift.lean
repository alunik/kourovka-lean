import K1939.Defs

set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1939
namespace Lift

variable {G : Type} [Group G] {H A D L : Subgroup G}

/-- On restricting the action to a proper subgroup, the section obtained
by intersecting both levels with that subgroup passes the test. -/
private theorem restrict_quiet (hc : Critical F G) (s : Slice H A D)
    (p : Pattern H A D) (lh : L ≤ H) (hn : L ≠ ⊤) :
    ∀ x ∈ L, ∀ y ∈ L, ∀ u ∈ A, u ∈ L → ⁅⁅x,y⁆,u⁆ ∈ D := by
  have ns (B : Subgroup G) (nb : H ≤ normalizer B) :
      (⊤ : Subgroup L) ≤ normalizer (B.subgroupOf L) := by
    intro x _
    exact Subgroup.le_normalizer_comap L.subtype (show (x : G) ∈ normalizer B from nb (lh x.2))
  have fx (x : L) (hx : Fixes A D (x : G)) :
      Fixes (A.subgroupOf L) (D.subgroupOf L) x :=
    fun u hu => hx u hu
  have s' : Slice (⊤ : Subgroup L) (A.subgroupOf L) (D.subgroupOf L) :=
    ⟨fun _ hu => s.da hu, le_top, ns A s.na, ns D s.nd,
      fun x hx => fx x (s.ab x hx), fun x hx => s.five x hx⟩
  have p' : Pattern (⊤ : Subgroup L) (A.subgroupOf L) (D.subgroupOf L) := by
    refine ⟨fun x _ => fx _ (p.fourth x (lh x.2)), ?_⟩
    intro x _ y _
    rcases p.pairs x (lh x.2) y (lh y.2) with h | ⟨h₁,h₂⟩
    · exact Or.inl (fx _ h)
    · exact Or.inr ⟨fx _ h₁, fx _ h₂⟩
  intro x hx y hy u hu hlu
  exact (hc.2 L hn).2 _ _ _ s' p' ⟨x,hx⟩ trivial ⟨y,hy⟩ trivial ⟨u,hlu⟩ hu

theorem bad_section (hc : Critical F G) (h : TwoFive G) :
    ∃ A D : Subgroup G, Slice ⊤ A D ∧ Pattern ⊤ A D ∧ ¬Quiet ⊤ A D := by
  have ng : ¬Good G := fun hg => hc.1 ⟨h, hg⟩
  simp only [Good, not_forall] at ng
  obtain ⟨H,A,D,s,p,b⟩ := ng
  have ht : H = ⊤ := by
    by_contra hn
    exact b fun x hx y hy u hu => restrict_quiet hc s p le_rfl hn x hx y hy u hu (s.ah hu)
  subst H
  exact ⟨A,D,s,p,b⟩

/-- The kernel of the action on the section. -/
private def kerAct (A D : Subgroup G) [D.Normal] : Subgroup G where
  carrier := {x | Fixes A D x}
  one_mem' := by intro u _; simp
  mul_mem' {x y} hx hy := by
    intro u hu
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact D.mul_mem ((inferInstance : D.Normal).conj_mem _ (hy u hu) x) (hx u hu)
  inv_mem' {x} hx := by
    intro u hu
    rw [commutatorElement_inv_left, ← commutatorElement_inv]
    exact (inferInstance : D.Normal).conj_mem' _ (D.inv_mem (hx u hu)) x

private instance normal_kerAct [A.Normal] [D.Normal] : (kerAct A D).Normal where
  conj_mem x hx g := by
    intro u hu
    have ht := (inferInstance : A.Normal).conj_mem' u hu g
    have h := (inferInstance : D.Normal).conj_mem _ (hx _ ht) g
    rw [conjugate_commutatorElement] at h
    simpa only [mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
      using h

/-- A subgroup that covers both the action and the section is the whole
critical group. -/
private theorem covers [A.Normal] [D.Normal] (hc : Critical F G)
    (s : Slice ⊤ A D) (p : Pattern ⊤ A D) (b : ¬Quiet ⊤ A D)
    (hk : L ⊔ kerAct A D = ⊤) (ha : A ≤ L ⊔ D) : L = ⊤ := by
  by_contra hn
  let K := kerAct A D
  have hl : ∀ x ∈ L, ∀ y ∈ L, ⁅x,y⁆ ∈ K := by
    intro x hx y hy u hu
    obtain ⟨v,hv,d,hd,rfl⟩ := mem_sup_of_normal_right.mp (ha hu)
    have va : v ∈ A := (A.mul_mem_cancel_right (s.da hd)).mp hu
    have hv' := restrict_quiet hc s p le_top hn x hx y hy v va hv
    have hd' := commutator_le.mp (commutator_le_right ⊤ D) ⁅x,y⁆ trivial d hd
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ v, mul_assoc]
    exact D.mul_mem hv' ((inferInstance : D.Normal).conj_mem _ hd' v)
  apply b
  intro x _ y _
  have decomp (z : G) : ∃ a ∈ L, ∃ k ∈ K, a * k = z :=
    mem_sup_of_normal_right.mp (show z ∈ L ⊔ kerAct A D by rw [hk]; trivial)
  obtain ⟨a,ha',k,hk',rfl⟩ := decomp x
  obtain ⟨c,hc',j,hj,rfl⟩ := decomp y
  let f := QuotientGroup.mk' K
  have fk : f k = 1 := (QuotientGroup.eq_one_iff _).mpr hk'
  have fj : f j = 1 := (QuotientGroup.eq_one_iff _).mpr hj
  have e : f ⁅a,c⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (hl _ ha' _ hc')
  change ⁅a*k,c*j⁆ ∈ K
  apply (QuotientGroup.eq_one_iff _).mp
  change f ⁅a*k,c*j⁆ = 1
  rw [map_commutatorElement, map_mul, map_mul, fk, fj, mul_one, mul_one, ← map_commutatorElement]
  exact e

private theorem sylow_sup {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    {q : ℕ} [Fact q.Prime] (T : Sylow q G) (hq : IsPGroup q (G ⧸ N)) :
    (T : Subgroup G) ⊔ N = ⊤ := by
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have ht : (T : Subgroup G).map f = ⊤ :=
    (T.mapSurjective hf).maximal_isPGroup.eq_of_le (hq.to_subgroup _) le_top
  have hs := Subgroup.map_eq_range_iff.mp (ht.trans (f.range_eq_top_of_surjective hf).symm)
  rw [codisjoint_iff, show f.ker = N from QuotientGroup.ker_mk' _] at hs
  exact hs

variable [Finite G]

/-- Minimize the upper level of the section by the Frattini argument. -/
private theorem first_normalizer [A.Normal] [D.Normal] (hc : Critical F G)
    (s : Slice ⊤ A D) (p : Pattern ⊤ A D) (b : ¬Quiet ⊤ A D) :
    ∃ P : Subgroup G, P.Normal ∧ IsPGroup 5 P ∧ P ≤ A ∧ A ≤ P ⊔ D := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := 5) (G := A)
  let P := S.map A.subtype
  have q5 : IsPGroup 5 (A ⧸ D.subgroupOf A) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf A) z
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (s.five x x.2)
  have pa : P ⊔ D = A := by
    have e := congrArg (Subgroup.map A.subtype) (sylow_sup S q5)
    rw [Subgroup.map_sup, map_subgroupOf_eq_of_le s.da, Subgroup.map_top, A.range_subtype] at e
    exact e
  refine ⟨P, ?_, S.isPGroup.map A.subtype, Subgroup.map_subtype_le _, pa.ge⟩
  have ak : A ≤ kerAct A D := fun x hx => s.ab x hx
  have fn : normalizer P ⊔ A = ⊤ := S.normalizer_sup_eq_top
  exact normalizer_eq_top_iff.mp (covers hc s p b
    (top_le_iff.mp (fn.ge.trans (sup_le_sup le_rfl ak)))
    (pa.ge.trans (sup_le_sup le_normalizer le_rfl)))

/-- If a normal 5-group and a 2-group generate, the 5-group is Sylow. -/
private theorem index_five {P T : Subgroup G} [P.Normal]
    (ht : IsPGroup 2 T) (hpt : P ⊔ T = ⊤) : ¬5 ∣ P.index := by
  obtain ⟨n,hn⟩ := ht.exists_card_eq
  have hd := P.relIndex_dvd_card T
  rw [← relIndex_sup_left T P, hpt, relIndex_top_right, hn] at hd
  intro h
  exact (by decide : ¬ (5 : ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow (h.trans hd))

/-- The second Frattini argument, stated for a normal product of a
2-group with a normal 5-group. -/
private theorem frattini_two {U B : Subgroup G} [B.Normal] [(U ⊔ B).Normal]
    (hu : IsPGroup 2 U) (hb : IsPGroup 5 B) : normalizer U ⊔ B = ⊤ := by
  let R := U ⊔ B
  have ur : U ≤ R := le_sup_left
  obtain ⟨S,hs⟩ := (hu.comap_subtype (K := R)).exists_le_sylow
  have us : U ≤ S.map R.subtype :=
    fun u h => ⟨⟨u,ur h⟩, hs h, rfl⟩
  have eq : S.map R.subtype = U := by
    have dis := (S.isPGroup.map R.subtype).disjoint_of_coprime hb (by decide)
    refine le_antisymm ?_ us
    intro x hx
    have xr : x ∈ U ⊔ B := Subgroup.map_subtype_le _ hx
    obtain ⟨u,hu',b,hb',rfl⟩ := mem_sup_of_normal_right.mp xr
    have sb := ((S.map R.subtype).mul_mem_cancel_left (us hu')).mp hx
    rw [Subgroup.disjoint_def.mp dis sb hb', mul_one]
    exact hu'
  have fr := S.normalizer_sup_eq_top
  rw [eq, show R = U ⊔ B from rfl, ← sup_assoc, sup_of_le_left le_normalizer] at fr
  exact fr

private theorem second_normalizer [A.Normal] [D.Normal] (hc : Critical F G)
    (s : Slice ⊤ A D) (p : Pattern ⊤ A D) (b : ¬Quiet ⊤ A D)
    {P T : Subgroup G} [P.Normal] (hp : IsPGroup 5 P) (ht : IsPGroup 2 T)
    (pa : P ≤ A) (hpt : P ⊔ T = ⊤) :
    (T ⊓ kerAct A D).Normal := by
  let U := T ⊓ kerAct A D
  let B := P ⊓ D
  have tu : T ≤ normalizer U :=
    (le_inf le_normalizer le_normalizer_of_normal).trans inf_normalizer_le_normalizer_inf
  have pu : ⁅P,U⁆ ≤ B := by
    refine le_inf (commutator_le_left P U) ?_
    rw [commutator_comm]
    exact commutator_le.mpr fun _ hx _ hy => hx.2 _ (pa hy)
  have pn : P ≤ normalizer (U ⊔ B : Subgroup G) := by
    rw [le_normalizer_iff_commutator_le_right, commutator_sup_left]
    exact sup_le (pu.trans le_sup_right) ((commutator_le_right P B).trans le_sup_right)
  have tn : T ≤ normalizer (U ⊔ B : Subgroup G) :=
    (le_inf tu le_normalizer_of_normal).trans (inf_normalizer_le_normalizer_sup U B)
  have : (U ⊔ B).Normal := normalizer_eq_top_iff.mp
    (top_le_iff.mp (hpt.ge.trans (sup_le pn tn)))
  have fn : normalizer U ⊔ B = ⊤ := frattini_two ht.to_inf_left hp.to_inf_left
  have bd : B ≤ D := inf_le_right
  have bk : B ≤ kerAct A D := fun x hx => s.ab x (s.da (bd hx))
  exact normalizer_eq_top_iff.mp (covers hc s p b
    (top_le_iff.mp (fn.ge.trans (sup_le_sup le_rfl bk)))
    (le_top.trans (fn.ge.trans (sup_le_sup le_rfl bd))))

omit [Finite G] in
private theorem lift_pattern [D.Normal] (p : Pattern ⊤ A D)
    {P T : Subgroup G} [P.Normal] [(T ⊓ kerAct A D).Normal]
    (hp : IsPGroup 5 P) (ht : IsPGroup 2 T) :
    Pattern T P ⊥ := by
  have dis : Disjoint (T ⊓ kerAct A D) P := ht.to_inf_left.disjoint_of_coprime hp (by decide)
  have acts : ∀ x ∈ T, Fixes A D x → Fixes P ⊥ x :=
    fun x hx h => commutator_le.mp (commutator_eq_bot_of_disjoint dis).le x ⟨hx,h⟩
  refine ⟨fun x hx => acts _ (T.pow_mem hx _) (p.fourth x trivial), ?_⟩
  intro x hx y hy
  have hxy := commutator_le_self T (commutator_mem_commutator hx hy)
  rcases p.pairs x trivial y trivial with h | ⟨h₁,h₂⟩
  · exact Or.inl (acts _ hxy h)
  · exact Or.inr ⟨acts _ (T.mul_mem hxy (T.inv_mem (T.pow_mem hx 2))) h₁,
      acts _ (T.mul_mem hxy (T.inv_mem (T.pow_mem hy 2))) h₂⟩

end Lift

open Lift

theorem critical_lift {G : Type} [Group G] [Finite G] (hc : Critical F G) (h : TwoFive G) :
    ∃ (P : Sylow 5 G) (T : Sylow 2 G), (P : Subgroup G).Normal ∧
      Pattern (T : Subgroup G) (P : Subgroup G) ⊥ := by
  obtain ⟨A,D,s,p,b⟩ := bad_section hc h
  have : A.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp s.na)
  have : D.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp s.nd)
  obtain ⟨P,np,hp,pa,ap⟩ := first_normalizer hc s p b
  obtain ⟨T⟩ := Sylow.nonempty (p := 2) (G := G)
  have q2 : IsPGroup 2 (G ⧸ kerAct A D) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (kerAct A D) z
    refine ⟨2, ?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (p.fourth x trivial)
  have pt : P ⊔ (T : Subgroup G) = ⊤ := covers hc s p b
    (top_le_iff.mp ((sylow_sup T q2).ge.trans (sup_le_sup le_sup_right le_rfl)))
    (ap.trans (sup_le_sup le_sup_left le_rfl))
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have := second_normalizer hc s p b hp T.isPGroup pa pt
  exact ⟨hp.toSylow (index_five T.isPGroup pt), T, np,
    lift_pattern (P := P) (T := (T : Subgroup G)) p hp T.isPGroup⟩

end K1939

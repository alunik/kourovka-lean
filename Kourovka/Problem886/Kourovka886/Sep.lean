import Kourovka886.Basic

open Set Topology
open scoped Pointwise
namespace Charin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]


namespace Separation

/-- Fibres of a nonconstant orbit map are cosets of a proper stabilizer. -/
private theorem compact_fibre (sm : Small G) {B : Type*} (f : G → B)
    (act : ∀ a g h, f g = f h → f (a * g) = f (a * h))
    (closed : IsClosed {g | f g = f 1}) (nontriv : ¬ ∀ g, f g = f 1)
    (b : B) : IsCompact {g | f g = b} := by
  let H : Subgroup G :=
    { carrier := {g | f g = f 1}
      one_mem' := rfl
      mul_mem' := by
        intro x y hx hy
        exact (act x y 1 hy).trans (by rw [mul_one]; exact hx)
      inv_mem' := by
        intro x hx
        simpa using (act x⁻¹ x 1 hx).symm }
  have hc : IsCompact (H : Set G) := sm H closed (by
    intro h
    apply nontriv
    intro g
    change g ∈ H
    rw [h]
    exact Subgroup.mem_top _)
  by_cases he : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := he
    have eq : {g | f g = f a} = (fun x => a * x) '' (H : Set G) := by
      ext g
      constructor
      · intro hg
        refine ⟨a⁻¹ * g, ?_, mul_inv_cancel_left a g⟩
        change f (a⁻¹ * g) = f 1
        simpa using act a⁻¹ g a hg
      · rintro ⟨x, hx, rfl⟩
        simpa using act a x 1 hx
    rw [eq]
    exact hc.image (continuous_const.mul continuous_id)
  · have h : {g | f g = b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨x, hx⟩
    rw [h]
    exact isCompact_empty

private theorem finite_orbit (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    {B : Type*} [Finite B] (f : G → B)
    (act : ∀ a g h, f g = f h → f (a * g) = f (a * h))
    (closed : IsClosed {g | f g = f 1}) : ∀ g, f g = f 1 := by
  by_contra h
  apply nc
  have eq : (Set.univ : Set G) = ⋃ b : B, {g | f g = b} :=
    Set.eq_univ_of_forall (fun g => Set.mem_iUnion.mpr ⟨f g, rfl⟩) |>.symm
  rw [eq]
  exact isCompact_iUnion (compact_fibre sm f act closed h)

variable {K : Subgroup G} [K.Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem conj_mul_apply (a b : G) (x : K) :
    MulAut.conjNormal (a * b) x = MulAut.conjNormal a (MulAut.conjNormal b x) := by
  rw [map_mul]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem conj_one_apply (x : K) : MulAut.conjNormal (1 : G) x = x := by
  rw [map_one]
  rfl

private theorem conj_cont (x : K) : Continuous (fun g : G => MulAut.conjNormal g x) := by
  apply Continuous.subtype_mk
  exact (continuous_id.mul continuous_const).mul continuous_id.inv

/-- If the subgroup J is stable under the ambient action, G acts trivially on K/J. -/
private theorem derived_le (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    [CompactSpace K] (J : Subgroup K) (ho : IsOpen (J : Set K))
    (stable : ∀ g : G, ∀ x : K, MulAut.conjNormal g x ∈ J ↔ x ∈ J) :
    commutator K ≤ J := by
  let : Finite (K ⧸ J) := J.quotient_finite_of_isOpen ho
  have fixed (x : K) (g : G) : (MulAut.conjNormal g x : K ⧸ J) = (x : K ⧸ J) := by
    let f : G → K ⧸ J := fun a => (MulAut.conjNormal a x : K ⧸ J)
    have act : ∀ a b c, f b = f c → f (a * b) = f (a * c) := by
      intro a b c h
      apply QuotientGroup.eq.mpr
      rw [conj_mul_apply, conj_mul_apply, ← map_inv, ← map_mul]
      exact (stable a _).mpr (QuotientGroup.eq.mp h)
    have closed : IsClosed {a | f a = f 1} := by
      simp only [f, QuotientGroup.eq, conj_one_apply]
      exact (J.isClosed_of_isOpen ho).preimage ((conj_cont x).inv.mul continuous_const)
    simpa only [f, conj_one_apply] using finite_orbit sm nc f act closed g
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  have h := QuotientGroup.eq.mp (fixed b⁻¹ a)
  rw [← map_inv, inv_inv] at h
  exact h

private def translate (J : Subgroup K) (g : G) : Set K :=
  {x | MulAut.conjNormal g⁻¹ x ∈ J}

private theorem trans_compact (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    [CompactSpace K] (J : Subgroup K) (ho : IsOpen (J : Set K))
    (bad : ¬ commutator K ≤ J) (L : Subgroup K) :
    IsCompact {g : G | translate J g = (L : Set K)} := by
  apply compact_fibre sm (translate J)
  · intro a b c h
    ext x
    change MulAut.conjNormal (a * b)⁻¹ x ∈ J ↔ MulAut.conjNormal (a * c)⁻¹ x ∈ J
    rw [mul_inv_rev, mul_inv_rev, conj_mul_apply, conj_mul_apply]
    exact Set.ext_iff.mp h (MulAut.conjNormal a⁻¹ x)
  · have eq : {g : G | translate J g = translate J 1} =
        ⋂ x : K, {g : G | MulAut.conjNormal g⁻¹ x ∈ J ↔ x ∈ J} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff, translate, inv_one,
        conj_one_apply]
    rw [eq]
    apply isClosed_iInter
    intro x
    by_cases hx : x ∈ J
    · simp only [hx, iff_true]
      exact (J.isClosed_of_isOpen ho).preimage ((conj_cont x).comp continuous_inv)
    · simp only [hx, iff_false]
      exact (ho.preimage ((conj_cont x).comp continuous_inv)).isClosed_compl
  · intro h
    apply bad
    apply derived_le sm nc J ho
    intro g x
    simpa only [translate, Set.mem_ofPred_eq, inv_inv, inv_one, conj_one_apply] using
      Set.ext_iff.mp (h g⁻¹) x

omit [TopologicalSpace G] [IsTopologicalGroup G] [K.Normal] in
private theorem finite_above (E : Subgroup K) [E.Normal] [E.FiniteIndex] :
    {J : Subgroup K | E ≤ J}.Finite := by
  let q := QuotientGroup.mk' E
  let f : Subgroup K → Set (K ⧸ E) := fun J => (J.map q : Set (K ⧸ E))
  apply Set.Finite.of_finite_image (f := f) (Set.toFinite _)
  intro J hJ L hL he
  apply Subgroup.map_injective_of_ker_le q
  · rw [QuotientGroup.ker_mk']
    exact hJ
  · rw [QuotientGroup.ker_mk']
    exact hL
  · exact SetLike.coe_injective he

private theorem outside (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G))
    [CompactSpace K] (E : Subgroup K) [E.Normal] [E.FiniteIndex]
    (ho : IsOpen (E : Set K)) :
    ∃ C : Set G, IsCompact C ∧ ∀ g : G, g ∉ C →
      commutator K ≤ E ⊔ E.comap (MulAut.conjNormal g).toMonoidHom := by
  let S := {J : Subgroup K | E ≤ J}
  let B := {J : Subgroup K | E ≤ J ∧ ¬ commutator K ≤ J}
  have hS : S.Finite := finite_above E
  have hB : B.Finite := hS.subset fun _ h => h.1
  let C := ⋃ J ∈ B, ⋃ L ∈ S, {g : G | translate J g = (L : Set K)}
  refine ⟨C, hB.isCompact_biUnion (fun J hJ => hS.isCompact_biUnion (fun L _ =>
    trans_compact sm nc J (Subgroup.isOpen_mono hJ.1 ho) hJ.2 L)), ?_⟩
  intro g hg
  by_contra hbad
  apply hg
  let J := E ⊔ E.comap (MulAut.conjNormal g).toMonoidHom
  let L := J.comap (MulAut.conjNormal g⁻¹).toMonoidHom
  have hJ : J ∈ B := ⟨le_sup_left, hbad⟩
  have hL : L ∈ S := by
    intro x hx
    change MulAut.conjNormal g⁻¹ x ∈ J
    apply (le_sup_right : E.comap (MulAut.conjNormal g).toMonoidHom ≤ J)
    change MulAut.conjNormal g (MulAut.conjNormal g⁻¹ x) ∈ E
    rw [← conj_mul_apply, mul_inv_cancel, conj_one_apply]
    exact hx
  exact Set.mem_biUnion hJ (Set.mem_biUnion hL rfl)

end Separation

theorem separates [T2Space G] [LocallyCompactSpace G] (sm : Small G) (nc : ¬ IsCompact (Set.univ : Set G)) : Separates G := by
  intro K U hK hU
  let : K.Normal := hK.1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.2
  let H := U.subgroupOf K
  have opH : IsOpen (H : Set K) := Subgroup.subgroupOf_isOpen K U hU
  let : Finite (K ⧸ H) := H.quotient_finite_of_isOpen opH
  let : H.FiniteIndex := H.finiteIndex_of_finite_quotient
  let E := H.normalCore
  have opE : IsOpen (E : Set K) :=
    E.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen opH))
  obtain ⟨C, hc, out⟩ := Separation.outside sm nc E opE
  refine ⟨C, hc, ?_⟩
  intro g hg x hx
  rw [← K.map_subtype_commutator] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨e, he, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (out g hg hy)
  refine ⟨z, z.property, H.normalCore_le hz, ?_⟩
  intro a ha
  have hm : z * (e * z)⁻¹ ∈ E := by
    simpa using E.inv_mem he
  exact hm ⟨a, ha⟩

end Charin

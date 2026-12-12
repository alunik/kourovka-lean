import Kourovka859.Basic

open Set Topology
open scoped Pointwise
namespace Protasov

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]


namespace Separation

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private def stabilizer {B : Type*} (f : G → B)
    (act : ∀ a g h, f g = f h → f (a * g) = f (a * h)) : Subgroup G :=
  { carrier := {g | f g = f 1}
    one_mem' := rfl
    mul_mem' := by
      intro x y hx hy
      exact (act x y 1 hy).trans (by rw [mul_one]; exact hx)
    inv_mem' := by
      intro x hx
      simpa using (act x⁻¹ x 1 hx).symm }

/-- A nonempty fibre is a right coset of a conjugate of the stabilizer. -/
private theorem thin_fibre {B : Type*} (f : G → B)
    (act : ∀ a g h, f g = f h → f (a * g) = f (a * h))
    (op : IsOpen {g | f g = f 1}) (nontriv : ¬ ∀ g, f g = f 1)
    (b : B) : Thin {g | f g = b} := by
  by_cases he : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := he
    let H := (stabilizer f act).comap (MulAut.conj a⁻¹).toMonoidHom
    have ho : IsOpen (H : Set G) :=
      op.preimage (show Continuous (fun g : G => a⁻¹ * g * (a⁻¹)⁻¹) by fun_prop)
    have hn : H ≠ ⊤ := by
      intro ht
      apply nontriv
      intro g
      have h : a * g * a⁻¹ ∈ H := ht.symm ▸ Subgroup.mem_top _
      change f (a⁻¹ * (a * g * a⁻¹) * (a⁻¹)⁻¹) = f 1 at h
      simpa [mul_assoc] using h
    have eq : {g | f g = f a} = {g | g * a⁻¹ ∈ H} := by
      ext g
      change f g = f a ↔ f (a⁻¹ * (g * a⁻¹) * (a⁻¹)⁻¹) = f 1
      simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      constructor
      · intro h
        simpa using act a⁻¹ g a h
      · intro h
        simpa using act a (a⁻¹ * g) 1 h
    rw [eq]
    exact Thin.coset H a ho hn
  · have h : {g | f g = b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨x, hx⟩
    rw [h]
    exact Thin.empty

omit [IsTopologicalGroup G] in
private theorem finite_orbit (nf : NoFinite G)
    {B : Type*} [Finite B] (f : G → B)
    (act : ∀ a g h, f g = f h → f (a * g) = f (a * h))
    (op : IsOpen {g | f g = f 1}) : ∀ g, f g = f 1 := by
  let H := stabilizer f act
  have : Finite (G ⧸ H) := by
    apply Finite.of_injective (fun x : G ⧸ H => f x.out)
    intro x y h
    have he : (x.out : G ⧸ H) = (y.out : G ⧸ H) := by
      apply QuotientGroup.eq.mpr
      change f (x.out⁻¹ * y.out) = f 1
      simpa using (act x.out⁻¹ x.out y.out h).symm
    simpa only [QuotientGroup.out_eq'] using he
  have ht := nf H op H.finiteIndex_of_finite_quotient
  intro g
  change g ∈ H
  rw [ht]
  exact Subgroup.mem_top _

omit [IsTopologicalGroup G] in
private theorem thin_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {t : ι → Set G} (ht : ∀ i ∈ s, Thin (t i)) : Thin (⋃ i ∈ s, t i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [Set.biUnion_empty]; exact Thin.empty
  | @insert i s _ _ ih =>
    rw [Set.biUnion_insert]
    exact Thin.union (ht i (Set.mem_insert _ _))
      (ih fun j hj => ht j (Set.mem_insert_of_mem _ hj))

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
private theorem derived_le (nf : NoFinite G)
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
    have op : IsOpen {a | f a = f 1} := by
      simp only [f, QuotientGroup.eq, conj_one_apply]
      exact ho.preimage ((conj_cont x).inv.mul continuous_const)
    simpa only [f, conj_one_apply] using finite_orbit nf f act op g
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  have h := QuotientGroup.eq.mp (fixed b⁻¹ a)
  rw [← map_inv, inv_inv] at h
  exact h

private def translate (J : Subgroup K) (g : G) : Set K :=
  {x | MulAut.conjNormal g⁻¹ x ∈ J}

/-- The normalizer is open by the tube lemma on the compact parameter space K. -/
private theorem trans_thin (nf : NoFinite G)
    [CompactSpace K] (J : Subgroup K) (ho : IsOpen (J : Set K))
    (bad : ¬ commutator K ≤ J) (L : Subgroup K) :
    Thin {g : G | translate J g = (L : Set K)} := by
  have act : ∀ a b c : G, translate J b = translate J c →
      translate J (a * b) = translate J (a * c) := by
    intro a b c h
    ext x
    change MulAut.conjNormal (a * b)⁻¹ x ∈ J ↔ MulAut.conjNormal (a * c)⁻¹ x ∈ J
    rw [mul_inv_rev, mul_inv_rev, conj_mul_apply, conj_mul_apply]
    exact Set.ext_iff.mp h (MulAut.conjNormal a⁻¹ x)
  apply thin_fibre (translate J) act
  · let p : G × K → K := fun a => MulAut.conjNormal a.1⁻¹ a.2
    have cp : Continuous p := by
      apply Continuous.subtype_mk
      change Continuous (fun a : G × K => a.1⁻¹ * a.2.val * (a.1⁻¹)⁻¹)
      fun_prop
    let W := {a : G × K | p a ∈ J ↔ a.2 ∈ J}
    have ow : IsOpen W := by
      have hc := (J.isClosed_of_isOpen ho).isOpen_compl
      have he : W = ((p ⁻¹' (J : Set K)) ∩ (Prod.snd ⁻¹' (J : Set K))) ∪
          ((p ⁻¹' (J : Set K)ᶜ) ∩ (Prod.snd ⁻¹' (J : Set K)ᶜ)) := by
        ext a
        simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_compl_iff, SetLike.mem_coe]
        tauto
      rw [he]
      exact ((ho.preimage cp).inter (ho.preimage continuous_snd)).union
        ((hc.preimage cp).inter (hc.preimage continuous_snd))
    obtain ⟨s,t,hs,_,h1,ht,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : G)))
      (isCompact_univ (X := K)) ow (by
        rintro ⟨g,x⟩ ⟨hg,_⟩
        change g = 1 at hg
        subst g
        change MulAut.conjNormal (1 : G)⁻¹ x ∈ J ↔ x ∈ J
        rw [inv_one, conj_one_apply])
    let H := stabilizer (translate J) act
    apply H.isOpen_of_mem_nhds
    apply Filter.mem_of_superset (hs.mem_nhds (h1 (Set.mem_singleton _)))
    intro g hg
    change translate J g = translate J 1
    ext x
    change MulAut.conjNormal g⁻¹ x ∈ J ↔ MulAut.conjNormal (1 : G)⁻¹ x ∈ J
    rw [inv_one, conj_one_apply]
    exact hsub (a := (g,x)) ⟨hg, ht (Set.mem_univ _)⟩
  · intro h
    apply bad
    apply derived_le nf J ho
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

private theorem outside (nf : NoFinite G)
    [CompactSpace K] (E : Subgroup K) [E.Normal] [E.FiniteIndex]
    (ho : IsOpen (E : Set K)) :
    ∃ C : Set G, Thin C ∧ ∀ g : G, g ∉ C →
      commutator K ≤ E ⊔ E.comap (MulAut.conjNormal g).toMonoidHom := by
  let S := {J : Subgroup K | E ≤ J}
  let B := {J : Subgroup K | E ≤ J ∧ ¬ commutator K ≤ J}
  have hS : S.Finite := finite_above E
  have hB : B.Finite := hS.subset fun _ h => h.1
  let C := ⋃ J ∈ B, ⋃ L ∈ S, {g : G | translate J g = (L : Set K)}
  refine ⟨C, thin_biUnion hB (fun J hJ => thin_biUnion hS (fun L _ =>
    trans_thin nf J (Subgroup.isOpen_mono hJ.1 ho) hJ.2 L)), ?_⟩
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

theorem separates [T2Space G] [LocallyCompactSpace G] (nf : NoFinite G) : Separates G := by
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
  obtain ⟨C, hc, out⟩ := Separation.outside nf E opE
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

end Protasov

import IAG.Local
/-!
A successor step inserts a fresh pattern for the requested map, then
encloses the old letters in finite closed sets for each of the two maps.
-/
set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup
universe u
variable {X : Type u} [Infinite X] {A S T : Set X} {h g : Aut X}

def side (h : Aut X) (i : Bool) : Aut X := if i then h else 1

def fit (h g : Aut X) (task : Bool × Pattern X) (S T : Set X) : Prop :=
  ∃ r : Equiv.Perm X, r '' task.2.L ⊆ T \ S ∧ Real (side h task.1 * g) task.2 r

omit [Infinite X] in
private theorem preserveVals {u v : Aut X} {K : Set X} (hl : LF u A)
    (hk : ∀ i ∈ S \ A, u⁻¹ (of i) ∈ span K)
    (hs : A ⊆ S) (he : Ag v u (S ∪ K)) : Set.EqOn (vals v) (vals u) S := by
  intro i hi
  refine Prod.ext (he _ (Or.inl hi)) ?_
  have hmem : u⁻¹ (of i) ∈ span (S ∪ K) := by
    by_cases ha : i ∈ A
    · exact mono (hs.trans Set.subset_union_left) (hl.cl i ha).2
    · exact mono Set.subset_union_right (hk i ⟨hi,ha⟩)
  change v⁻¹ (of i) = u⁻¹ (of i)
  apply v.injective
  rw [he.word hmem, MulAut.apply_inv_self, MulAut.apply_inv_self]

private theorem putPattern (comp : Completion X) (hh : IA h) (hs : stable h g A)
    (ha : A ⊆ S) (hf : (S \ A).Finite) (hsm : Small S) (t : Bool × Pattern X) :
    ∃ (v : Aut X) (r : Equiv.Perm X), IA v ∧ Ag v g S ∧
      Disjoint (r '' t.2.L) S ∧ Real (side h t.1 * v) t.2 r := by
  let c := side h t.1
  have ic : IA c := by unfold c side; split <;> first | exact hh | exact ia_one
  have lc : LF (c * g) A := by
    unfold c side
    split
    · exact hs.2.2
    · simpa only [one_mul] using hs.2.1
  obtain ⟨u,r,iu,eu,hd,hr⟩ := install comp (ic.mul hs.1) lc ha hsm hf t.2
  refine ⟨c⁻¹ * u,r,ic.inv.mul iu,?_,hd,?_⟩
  · intro j hj
    rw [MulAut.mul_apply, eu j hj, MulAut.mul_apply, MulAut.inv_apply_self]
  · change Real (c * (c⁻¹ * u)) t.2 r
    rwa [mul_inv_cancel_left]

private theorem blocks (comp : Completion X) (hh : IA h) (hs : stable h g A)
    (ha : A ⊆ S) (hf : (S \ A).Finite) (hsm : Small A) :
    ∃ (v : Aut X) (T : Set X), S ⊆ T ∧ (T \ A).Finite ∧
        Ag v g S ∧ progress h v S T := by
  obtain ⟨b,ib,eb,lb,_⟩ := localise comp hs.1 hs.2.1 hsm hf
  have eag : Ag b g S := fun i hi => eb i (Or.inr hi)
  have sb := hs.ag ib (fun i hi => eag i (ha hi))
  obtain ⟨K,hsk,hkf,ck⟩ := sb.2.1.freeze hf lb
  obtain ⟨d,id',ed,ld,_⟩ := localise comp (hh.mul ib) sb.2.2 hsm hkf
  let v := h⁻¹ * d
  have iv : IA v := hh.inv.mul id'
  have ev : Ag v b K := by
    intro i hi
    change h⁻¹ (d (of i)) = b (of i)
    rw [ed i (Or.inr hi), MulAut.mul_apply, MulAut.inv_apply_self]
  have sv := sb.ag iv (fun i hi => ev i (hsk (ha hi)))
  have ld' : LF (h * v) Set.univ := by unfold v; rwa [mul_inv_cancel_left]
  obtain ⟨T,hkt,htf,ct⟩ := sv.2.2.freeze hkf ld'
  refine ⟨v,T,hsk.trans hkt,htf,fun i hi => (ev i (hsk hi)).trans (eag i hi),
    iv, ?_, fun i hi => ct i (hsk hi)⟩
  intro i hi
  obtain ⟨L,hf',hl,hk,hc⟩ := ck.ag ev i hi
  exact ⟨L,hf',hl,hk.trans hkt,hc⟩

theorem successor (comp : Completion X) (hh : IA h) (task : X → Bool × Pattern X)
    (w : Aut X) (A S : Set X) (x : X) (hs : stable h w A) (ha : A ⊆ S)
    (hf : (S \ A).Finite) (hsm : Small S) :
    ∃ (v : Aut X) (T : Set X), S ⊆ T ∧ x ∈ T ∧ (T \ S).Finite ∧
           Set.EqOn (vals v) (vals w) S ∧ stable h v A ∧ progress h v S T ∧
           fit h v (task x) S T := by
  obtain ⟨K,hk,hm⟩ := finite_values w⁻¹ hf
  have hsa : Small A := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ha) hsm
  let B := S ∪ K
  have hsb : S ⊆ B := Set.subset_union_left
  have hb : (B \ A).Finite := (hf.union hk).subset (by
    rintro i ⟨hi,hn⟩
    exact hi.imp_left (fun h => ⟨h,hn⟩))
  obtain ⟨g,r,ig,eg,hd,hr⟩ := putPattern comp hh hs (ha.trans hsb) hb
    (hsm.union (small_fin hk)) (task x)
  let R := r '' (task x).2.L
  let U := insert x (B ∪ R)
  have hbu : B ⊆ U := Set.subset_union_left.trans (Set.subset_insert _ _)
  have hru : R ⊆ U := Set.subset_union_right.trans (Set.subset_insert _ _)
  have hu : (U \ A).Finite := ((hb.union ((task x).2.fl.image r)).insert x).subset (by
    rintro i ⟨hi,hn⟩
    rcases hi with hx|hi
    · exact Or.inl hx
    · exact Or.inr (hi.imp_left (fun h => ⟨h,hn⟩)))
  obtain ⟨v,T,hut,ft,ev,pg⟩ := blocks comp hh
    (hs.ag ig (fun i hi => eg i (hsb (ha hi)))) ((ha.trans hsb).trans hbu) hu hsa
  have eq : Ag v w B := fun i hi => (ev i (hbu hi)).trans (eg i hi)
  refine ⟨v,T,(hsb.trans hbu).trans hut, hut (Set.mem_insert _ _),
    ft.subset (fun _ hi => ⟨hi.1,fun h => hi.2 (ha h)⟩),
    preserveVals hs.2.1 hm ha eq, hs.ag pg.1 (fun i hi => eq i (hsb (ha hi))),
    ⟨pg.1,fun i hi => pg.2.1 i (hbu (hsb hi)),fun i hi => pg.2.2 i (hbu (hsb hi))⟩,
    r,fun _ hm => ⟨hut (hru hm),fun hh => Set.disjoint_left.mp hd hm (hsb hh)⟩,hr.1,?_⟩
  intro i hi
  exact ((ev.left _) _ (hru ⟨_,hi,rfl⟩)).trans (hr.2 i hi)
end IAG

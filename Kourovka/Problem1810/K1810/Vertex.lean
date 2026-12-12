import K1810.Defs

/-! Vertices and homomorphisms.  The intersection argument needs only a
perfect common image, and does not require the homomorphism to be onto. -/

set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1810

variable {G H : Type} [Group G] [Group H] {I J : Subgroup G}

/-- Intersecting the image chain with a subnormal subgroup of the range
allows an arbitrary homomorphism, including an inclusion. -/
private theorem image_inter_subnormal (f : G →* H) {B : Subgroup H}
    (hB : B.IsSubnormal) (hle : B ≤ f.range) (hI : I.IsSubnormal) :
    (I.map f ⊓ B).IsSubnormal := by
  induction hI with
  | top => rwa [Subgroup.map_top, inf_eq_right.mpr hle]
  | step A C hac _ hn ih =>
    refine .step _ _ (inf_le_inf (map_mono hac) le_rfl) ih ?_
    apply normal_subgroupOf_of_le_normalizer
    have hn' : C ≤ normalizer A := (normal_subgroupOf_iff_le_normalizer hac).mp hn
    exact (inf_le_inf ((map_mono hn').trans (A.le_normalizer_map f)) B.le_normalizer).trans
      inf_normalizer_le_normalizer_inf

/-- One step in the second chain.  Descend the first chain using
commutators in the intersection at each step. -/
private theorem perfect_inter_step (f : G →* H) {L : Subgroup H}
    (hp : ⁅L, L⁆ = L) {B C : Subgroup G} (hbc : B ≤ C)
    (hn : (B.subgroupOf C).Normal) (hb : L ≤ B.map f)
    (hi : I.IsSubnormal) (hic : L ≤ (I ⊓ C).map f) :
    L ≤ (I ⊓ B).map f := by
  have hnb := (normal_subgroupOf_iff_le_normalizer hbc).mp hn
  induction hi with
  | top => simpa using hb
  | step A D had _ hna ih =>
    have hna' := (normal_subgroupOf_iff_le_normalizer had).mp hna
    have hd := ih (hic.trans (map_mono (inf_le_inf had le_rfl)))
    have comm : ⁅D ⊓ B, A ⊓ C⁆ ≤ A ⊓ B := by
      refine le_inf ?_ ?_
      · exact (commutator_mono inf_le_left inf_le_left).trans
          (le_normalizer_iff_commutator_le_right.mp hna')
      · exact (commutator_mono inf_le_right inf_le_right).trans
          (le_normalizer_iff_commutator_le_left.mp hnb)
    exact hp.ge.trans ((commutator_le_map_commutator hd hic).trans (map_mono comm))

/-- The image of an intersection contains every perfect subgroup
contained in both images of the subnormal subgroups. -/
theorem perfect_le_map_inf (hI : I.IsSubnormal) (hJ : J.IsSubnormal)
    (f : G →* H) {L : Subgroup H} (hp : ⁅L, L⁆ = L)
    (hi : L ≤ I.map f) (hj : L ≤ J.map f) : L ≤ (I ⊓ J).map f := by
  induction hJ with
  | top => simpa using hi
  | step B C hbc _ hn ih =>
    exact perfect_inter_step f hp hbc hn hj hI (ih (hj.trans (map_mono hbc)))

theorem map_inf_of_perfect (hI : I.IsSubnormal) (hJ : J.IsSubnormal)
    (f : G →* H) (hperf : ⁅I.map f, I.map f⁆ = I.map f)
    (hle : I.map f ≤ J.map f) : (I ⊓ J).map f = I.map f :=
  le_antisymm (map_mono inf_le_left) (perfect_le_map_inf hI hJ f hperf le_rfl hle)

/-- An image determines a subgroup of I once the subgroup contains
the part of the kernel in I. -/
private theorem eq_of_image_kernel (f : G →* H) (hle : J ≤ I)
    (hk : I ⊓ f.ker ≤ J) (hm : I.map f ≤ J.map f) : J = I := by
  refine le_antisymm hle ?_
  intro i hi
  obtain ⟨j, hj, hji⟩ := hm (mem_map_of_mem f hi)
  have h : j⁻¹ * i ∈ I ⊓ f.ker :=
    ⟨I.mul_mem (I.inv_mem (hle hj)) hi, by
      change f (j⁻¹ * i) = 1
      rw [map_mul, map_inv, hji, inv_mul_cancel]⟩
  simpa using J.mul_mem hj (hk h)

/-- No proper subnormal subgroup of a vertex can still surject onto
a nontrivial image of the vertex. -/
theorem Vert.eq_of_map_eq (hI : Vert I) (hJ : J.IsSubnormal)
    (hle : J ≤ I) (f : G →* H) (hne : I.map f ≠ ⊥)
    (heq : J.map f = I.map f) : J = I := by
  by_contra hji
  have hk : I ⊓ f.ker < I := lt_of_le_not_ge inf_le_left fun h =>
    hne ((map_eq_bot_iff I).mpr (h.trans inf_le_right))
  apply hI.2.2.2 J (I ⊓ f.ker) hJ (hI.1.inf (MonoidHom.normal_ker f).isSubnormal)
    (lt_of_le_of_ne hle hji) hk
  exact eq_of_image_kernel f (sup_le hle inf_le_left) le_sup_right
    (heq.ge.trans (map_mono le_sup_left))

theorem Vert.map_inj (hI : Vert I) (hJ : Vert J) (f : G →* H)
    (hne : I.map f ≠ ⊥) (heq : I.map f = J.map f) : I = J := by
  have hp : ⁅I.map f, I.map f⁆ = I.map f := by
    rw [← Subgroup.map_commutator, hI.2.2.1]
  have h := map_inf_of_perfect hI.1 hJ.1 f hp heq.le
  have hsn := hI.1.inf hJ.1
  exact (hI.eq_of_map_eq hsn inf_le_left f hne h).symm.trans
    (hJ.eq_of_map_eq hsn inf_le_right f (heq ▸ hne) (h.trans heq))

private theorem map_restricted_comap (f : G →* H) {B : Subgroup H}
    (hb : B ≤ I.map f) : (I ⊓ B.comap f).map f = B := by
  refine le_antisymm (map_le_iff_le_comap.mpr inf_le_right) ?_
  intro b h
  obtain ⟨a, ha, rfl⟩ := hb h
  exact ⟨a, ⟨ha, h⟩, rfl⟩

theorem Vert.map_of_subnormal (hI : Vert I) (f : G →* H)
    (hs : (I.map f).IsSubnormal) (hne : I.map f ≠ ⊥) : Vert (I.map f) := by
  refine ⟨hs, hne, by rw [← Subgroup.map_commutator, hI.2.2.1], ?_⟩
  intro A B ha hb hla hlb he
  have ha' := map_restricted_comap f hla.le
  have hb' := map_restricted_comap f hlb.le
  have ltA : I ⊓ A.comap f < I := lt_of_le_not_ge inf_le_left fun h =>
    hla.not_ge ((map_mono h).trans ha'.le)
  have ltB : I ⊓ B.comap f < I := lt_of_le_not_ge inf_le_left fun h =>
    hlb.not_ge ((map_mono h).trans hb'.le)
  apply hI.2.2.2 _ _ (hI.1.inf (ha.comap f)) (hI.1.inf (hb.comap f)) ltA ltB
  apply eq_of_image_kernel f (sup_le inf_le_left inf_le_left)
  · exact (inf_le_inf le_rfl (ker_le_comap f A)).trans le_sup_left
  · rw [Subgroup.map_sup, ha', hb', he]

theorem Vert.map (h : Vert I) (f : G →* H) (hf : Function.Surjective f)
    (hne : I.map f ≠ ⊥) : Vert (I.map f) :=
  h.map_of_subnormal f (h.1.map hf) hne

theorem Vert.comap_of_injective {B : Subgroup H} (hB : Vert B)
    (f : G →* H) (hf : Function.Injective f) (hle : B ≤ f.range) :
    Vert (B.comap f) := by
  have he := map_comap_eq_self hle
  refine ⟨hB.1.comap f, ?_, ?_, ?_⟩
  · intro h
    apply hB.2.1
    rw [← he, h, Subgroup.map_bot]
  · apply Subgroup.map_injective hf
    rw [Subgroup.map_commutator, he, hB.2.2.1]
  · intro A C ha hc hla hlc heq
    have la : A.map f < B := (map_lt_map_iff_of_injective hf).mpr hla |>.trans_eq he
    have lc : C.map f < B := (map_lt_map_iff_of_injective hf).mpr hlc |>.trans_eq he
    have sna := image_inter_subnormal f hB.1 hle ha
    have snc := image_inter_subnormal f hB.1 hle hc
    rw [inf_eq_left.mpr la.le] at sna
    rw [inf_eq_left.mpr lc.le] at snc
    apply hB.2.2.2 _ _ sna snc la lc
    rw [← Subgroup.map_sup, heq, he]

theorem vert_map_iff (f : G →* H) (hf : Function.Injective f)
    (hs : f.range.IsSubnormal) (I : Subgroup G) : Vert (I.map f) ↔ Vert I := by
  have hle : I.map f ≤ f.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  constructor
  · intro h
    simpa only [comap_map_eq_self_of_injective hf] using h.comap_of_injective f hf hle
  · intro h
    have hsn := image_inter_subnormal f hs le_rfl h.1
    rw [inf_eq_left.mpr hle] at hsn
    exact h.map_of_subnormal f hsn (mt (I.map_eq_bot_iff_of_injective hf).mp h.2.1)

theorem vert_lift [Finite G] (f : G →* H) (hf : Function.Surjective f)
    {B : Subgroup H} (hB : Vert B) : ∃ I : Subgroup G, Vert I ∧ I.map f = B := by
  let P : Subgroup G → Prop := fun K => K.IsSubnormal ∧ K.map f = B
  have hex : ∃ K, P K := ⟨B.comap f, hB.1.comap f, map_comap_eq_self_of_surjective hf B⟩
  obtain ⟨K, hK, hmin⟩ := exists_minimal_of_wellFoundedLT P hex
  have hs : K.IsSubnormal := hK.1
  have he : K.map f = B := hK.2
  refine ⟨K, ⟨hs, ?_, ?_, ?_⟩, he⟩
  · intro h
    apply hB.2.1
    rw [← he, h, Subgroup.map_bot]
  · have hl : ⁅K, K⁆ ≤ K := commutator_le_of_le le_rfl le_rfl
    have hc : ⁅K, K⁆.IsSubnormal :=
      .step _ K hl hs (normal_subgroupOf_of_le_normalizer (normalizer_commutator_ge_left K K))
    have hm : ⁅K, K⁆.map f = B := by rw [Subgroup.map_commutator, he, hB.2.2.1]
    exact le_antisymm hl (hmin ⟨hc, hm⟩ hl)
  · intro A C ha hc hla hlc heq
    have ha' : A.map f < B :=
      lt_of_le_of_ne ((map_mono hla.le).trans he.le) fun h => hla.not_ge (hmin ⟨ha, h⟩ hla.le)
    have hc' : C.map f < B :=
      lt_of_le_of_ne ((map_mono hlc.le).trans he.le) fun h => hlc.not_ge (hmin ⟨hc, h⟩ hlc.le)
    apply hB.2.2.2 _ _ (ha.map hf) (hc.map hf) ha' hc'
    rw [← Subgroup.map_sup, heq, he]

end K1810

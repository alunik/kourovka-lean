import K348.Base

/-!
# Soundness of marks in a hereditary radical

We adapt the largest-normal-member construction from the 3.49 development.
The mark rules require both directions of transfer along a normal inclusion.
-/

set_option autoImplicit false
universe u

namespace K348
open Subgroup

namespace MarkSound

/-- The join of the normal X-subgroups of G. -/
def hull (X : Cls.{u}) (G : Type u) [Group G] : Subgroup G :=
  ⨆ N : {N : Subgroup G // N.Normal ∧ X N}, N.val

variable {X Y : Cls.{u}} {G H : Type u} [Group G] [Group H]

lemma le_hull (N : Subgroup G) (hn : N.Normal) (hN : X N) : N ≤ hull X G :=
  le_iSup (fun K : {K : Subgroup G // K.Normal ∧ X K} => K.val) ⟨N, hn, hN⟩

lemma hull_mem (hx : Radical X) : X (hull X G) := by
  apply hx.join
  intro M hM
  suffices hull X G ≤ M.map (hull X G).subtype by
    apply top_le_iff.mp
    apply Subgroup.map_subtype_le_map_subtype.mp
    rwa [Subgroup.map_top, Subgroup.range_subtype]
  unfold hull
  apply iSup_le
  rintro ⟨N, hn, hN⟩
  have hle := le_hull N hn hN
  let e := (Subgroup.subgroupOfEquivOfLe hle).symm
  have hm := hM (N.subgroupOf (hull X G)) (hn.subgroupOf (hull X G))
    (hx.image e.toMonoidHom e.surjective hN)
  exact fun x h => ⟨⟨x, hle h⟩, hm h, rfl⟩

lemma map_le_hull (hx : Radical X) (f : G →* H) (hf : Function.Surjective f) :
    (hull X G).map f ≤ hull X H := by
  unfold hull
  rw [Subgroup.map_iSup]
  apply iSup_le
  rintro ⟨N, hn, hN⟩
  exact le_hull _ (hn.map f hf) (hx.image _ (f.subgroupMap_surjective N) hN)

lemma characteristic (hx : Radical X) : (hull X G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  exact map_le_hull hx e.toMonoidHom e.surjective

/-- A characteristic subgroup of a normal subgroup is normal in the ambient group. -/
lemma up (hx : Radical X) {N : Subgroup G} (hn : N.Normal) {x : N}
    (h : x ∈ hull X N) : (x : G) ∈ hull X G := by
  have : (hull X N).Characteristic := characteristic hx
  have hX := hx.image _ (N.subtype.subgroupMap_surjective (hull X N)) (hull_mem hx)
  exact le_hull _ inferInstance hX (Subgroup.mem_map_of_mem N.subtype h)

/-- Inside N the intersection with the ambient radical belongs to X by heredity. -/
lemma down (hx : Radical X) {N : Subgroup G} (hn : N.Normal) {x : N}
    (h : (x : G) ∈ hull X G) : x ∈ hull X N := by
  let K := hull X G
  have : K.Characteristic := characteristic hx
  have hI : ((N ⊓ K).subgroupOf K).Normal := by
    rw [inf_subgroupOf_right]
    exact hn.subgroupOf K
  let e := (subgroupOfEquivOfLe (inf_le_right : N ⊓ K ≤ K)).trans
    (subgroupOfEquivOfLe (inf_le_left : N ⊓ K ≤ N)).symm
  have hX := hx.image e.toMonoidHom e.surjective (hx.normal _ hI (hull_mem hx))
  rw [inf_subgroupOf_left] at hX
  exact le_hull (K.subgroupOf N) normal_subgroupOf hX h

lemma trivial [Subsingleton G] (hx : Radical X) : X G := by
  apply hx.join
  intro M _
  exact Subsingleton.elim M ⊤

lemma left (hx : Radical X) (hy : Radical Y) (h : X G) : ProdCls X Y G := by
  let e := (Subgroup.topEquiv (G := G)).symm
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact ⟨⊤, inferInstance, hx.image e.toMonoidHom e.surjective h, trivial hy⟩

lemma right (hx : Radical X) (hy : Radical Y) (h : Y G) : ProdCls X Y G := by
  let e := (QuotientGroup.quotientBot (G := G)).symm
  exact ⟨⊥, inferInstance, trivial hx, hy.image e.toMonoidHom e.surjective h⟩

end MarkSound

open MarkSound

/-- Every individual deduction stays inside the largest normal X-subgroup. -/
theorem mark_sound {X R : Cls.{u}} (hx : Radical X) {v : Vertex.{u}} {S : Table.{u}}
    (hs : X S) {G : Type u} [Group G] {x : G} (hm : Mark R v S x) :
    x ∈ hull X G := by
  induction hm with
  | seed x => exact le_hull ⊤ normal_top (hx.normal ⊤ normal_top hs) (mem_top x)
  | one _ _ => exact (hull X _).one_mem
  | div _ _ ihx ihy => exact (hull X _).div_mem ihx ihy
  | image f hf _ ih => exact map_le_hull hx f hf (Subgroup.mem_map_of_mem f ih)
  | up hn _ _ _ ih => exact MarkSound.up hx hn ih
  | down hn _ ih => exact MarkSound.down hx hn ih

theorem full_sound {X R : Cls.{u}} (hx : Radical X) {v : Vertex.{u}} {S : Table.{u}}
    (hs : X S) {G : Type u} [Group G] (h : Full R v S G) : X G := by
  have : (hull X G).Characteristic := characteristic hx
  apply hx.join
  intro M hM
  apply top_le_iff.mp
  exact fun x _ => hM (hull X G) inferInstance (hull_mem hx) (mark_sound hx hs (h.2 x))

/-- An actual product admits every tested extension of fully marked groups. -/
theorem safe_of_product {X Y R : Cls.{u}} (hx : Radical X) (hy : Radical Y)
    (he : ProdCls X Y = R) (v : Vertex.{u}) (ha : Nontrivial v.A) (hb : Nontrivial v.B)
    (hA : X v.A) (hB : Y v.B) : Safe R v := by
  subst R
  refine ⟨ha, hb, MarkSound.left hx hy hA, MarkSound.right hx hy hB, ?_⟩
  intro E _ _ L hn hL hQ
  exact ⟨L, hn, full_sound hx hA hL, full_sound hy hB hQ⟩

end K348

import K1537.Derived
import K1537.Choice

namespace K1537
open Subgroup
universe u
variable {G Q : Type u} [Group G] [Group Q]

def SolubleStep.{v} : Prop :=
  ∀ {A : Type v} [Group A] {Y : Set A}, Invar Y → Engel Y → NilFin Y

def AccStep.{v} : Prop :=
  ∀ (A : Type v) [Group A] [Group.FG A] [Group.IsNilpotent A]
      (F : Set (Subgroup A)), F.Nonempty → ∃ K ∈ F, ∀ J ∈ F, K ≤ J → J ≤ K

lemma pair_map (f : G →* Q) {x y : G} {n : ℕ}
    (h : (fun a => br a y)^[n] x = 1) :
    (fun a => br a (f y))^[n] (f x) = 1 := by
  have he : f ((fun a => br a y)^[n] x) = (fun a => br a (f y))^[n] (f x) := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp [br]
  rw [← he,h,map_one]

lemma nil_image (tn : SolubleStep.{u}) {X : Set G} (hx : Invar X) (he : Engel X)
    {s : Set G} (hs : s.Finite) (hsx : s ⊆ X)
    (f : closure s →* Q) (hf : Function.Surjective f) [Group.IsSolvable Q] :
    Group.IsNilpotent Q ∧ Group.FG Q := by
  let H := closure s
  let T := H.subtype ⁻¹' s
  let Y := f '' (H.subtype ⁻¹' X)
  have hfT : (f '' T).Finite := (hs.preimage H.subtype_injective.injOn).image _
  have hgen : closure (f '' T) = ⊤ := by
    rw [← MonoidHom.map_closure]
    change (closure ((closure s).subtype ⁻¹' s)).map f = ⊤
    rw [closure_preimage_eq_top, map_top_of_surjective _ hf]
  have hy : Invar Y := by
    rintro _ ⟨x,hx',rfl⟩ g
    obtain ⟨b,rfl⟩ := hf g
    exact ⟨b⁻¹ * x * b, hx _ hx' b, by simp⟩
  have hy' : Engel Y := by
    rintro _ ⟨x,h1,rfl⟩ _ ⟨y,h2,rfl⟩
    obtain ⟨n,hn⟩ := he _ h1 _ h2
    refine ⟨n, pair_map f ?_⟩
    apply H.subtype_injective
    rw [map_one]
    have e : ∀ m : ℕ, H.subtype ((fun a => br a y)^[m] x) =
        (fun a => br a (H.subtype y))^[m] (H.subtype x) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp [br]
    exact (e n).trans hn
  refine ⟨Group.isNilpotent_top.mp ?_, Group.fg_iff.mpr ⟨_,hgen,hfT⟩⟩
  rw [← hgen]
  exact tn hy hy' _ hfT (Set.image_mono (Set.preimage_mono hsx)) inferInstance

lemma bounded_der (tn : SolubleStep.{u}) (ta : AccStep.{u})
    {X : Set G} (hx : Invar X) (he : Engel X)
    {s : Set G} (hs : s.Finite) (hsx : s ⊆ X) (d : ℕ) :
    BoundedImages (closure s) (der (closure s) d) := by
  let H := closure s
  let N := Subgroup.derivedSeries H d
  let : N.Normal := Subgroup.derivedSeries_normal H d
  let Q := H ⧸ N
  let p : H →* Q := QuotientGroup.mk' N
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective N
  let : Group.IsSolvable Q := by
    refine ⟨⟨d, ?_⟩⟩
    rw [← Subgroup.map_derivedSeries_eq hp, Subgroup.map_eq_bot_iff]
    exact (QuotientGroup.ker_mk' N).ge
  obtain ⟨hN,hF⟩ := nil_image tn hx he hs hsx p hp
  let := hN
  let := hF
  intro F hne hsub
  let q := fun A : Subgroup G => (A.subgroupOf H).map p
  obtain ⟨_,⟨I,hi,rfl⟩,hmax⟩ := ta Q (q '' F) (hne.image _)
  refine ⟨I,hi,fun J hj hij x hxj => ?_⟩
  have hle : q J ≤ q I :=
    hmax (q J) ⟨J,hj,rfl⟩ (map_mono (subgroupOf_mono H hij))
  let a : H := ⟨x,hsub J hj hxj⟩
  have hin : p a ∈ q J := ⟨a,hxj,rfl⟩
  obtain ⟨i,hii,hpi⟩ := hle hin
  refine ⟨(i : G),hii,?_⟩
  have hmem : i⁻¹ * a ∈ N := by
    rw [← QuotientGroup.ker_mk' N]
    change p (i⁻¹ * a) = 1
    rw [map_mul,map_inv,hpi,inv_mul_cancel]
  rw [← der_map]
  exact ⟨i⁻¹ * a,hmem,rfl⟩

end K1537

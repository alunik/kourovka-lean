import K855.Product
import K855.Enlarge
import K855.DetectBase

noncomputable section
namespace K855
open scoped Classical
universe u
variable {G H K : Type u} [Group G] [Group H] [Group K] {A B C D : QVar.{u}}

theorem right_reflect (hD : Pattern D) (h : Incl (A * D) (C * D)) : Incl A C := by
  intro G _ hG
  apply QVar.fg
  intro U hu
  obtain ⟨Y, _, hy, e, he, hr⟩ := embed_res (X := U) hD
  exact ext_res_sub (A := C) (B := D) (h _ (ext_wreath (QVar.sg hG U) hy)) e he hr

theorem to_factor (pD : Pattern D) (h : Incl (C * D) (A * B))
    (G : Type u) [Group G] [Group.FG G] (hc : C G) : Ext A (SClass B D) G := by
  obtain ⟨Y, _, hy, e, he, hr⟩ := embed_res (X := G) pD
  obtain ⟨Z, _, f, ha, hb⟩ := (show Ext A B (G ≀ᵣ Y) from h _ (ext_wreath hc hy))
  let k := f.comp e
  let j : k.rangeRestrict.ker →* f.ker :=
    (e.comp k.rangeRestrict.ker.subtype).codRestrict _ (fun x =>
      congrArg Subtype.val (show k.rangeRestrict x.val = 1 from x.property))
  refine ⟨k.range, _, k.rangeRestrict, QVar.sub ha j
    (fun _ _ eq => Subtype.ext (he (congrArg Subtype.val eq))), Z, _, k.range.subtype,
    hb, k.range.subtype_injective, ?_⟩
  rintro ⟨_, x, rfl⟩
  exact res_map f (hr x)

theorem from_factor (hne : ¬ Incl B D) (h : Incl (A * B) (C * D))
    (G : Type u) [Group G] [Group.FG G] (hg : Ext A (SClass B D) G) : C G := by
  obtain ⟨U, _, f, ha, hu⟩ := hg
  have ht := sclass_sub hu f.range.subtype f.range.subtype_injective
  obtain ⟨Y, _, hy, e, hi, hr⟩ :=
    enlarge f.rangeRestrict f.rangeRestrict_surjective ht (not_incl hne)
  have hk : A f.rangeRestrict.ker := by rwa [MonoidHom.ker_rangeRestrict]
  exact ext_res_sub (A := C) (B := D) (h _ (ext_wreath hk hy)) e hi hr


theorem ext_sub_right {S : Cls.{u}} {T : Cls.{u}}
    (hs : ∀ (U : Type u) [Group U], S U → T U) (he : Ext A S G) : Ext A T G := by
  obtain ⟨Y, _, f, hk, hY⟩ := he
  exact ⟨Y, _, f, hk, hs Y hY⟩

theorem residual_wreath (hne : ¬ Incl B D) (h : Incl (A * B) (C * D))
    {X T : Type u} [Group X] [Group T] (ha : A X) (ht : SClass B D T) :
    C (X ≀ᵣ T) := by
  apply QVar.fg
  intro U hu
  have hw := ext_wreath_aux (S := SClass B D) ha ht
  exact from_factor hne h U (hw.pre U.subtype U.subtype_injective)


theorem factor_eq (pD : Pattern D) (hne : ¬ Incl B D) (heq : A * B = C * D)
    (det : ∀ (U : Type u) [Group U] [Group.FG U], Approx (SClass B D) U → SClass B D U) :
    C = A * betweenQ B D := by
  have h : Incl (A * B) (C * D) := by rw [heq]; exact fun _ _ h => h
  have h' : Incl (C * D) (A * B) := by rw [heq]; exact fun _ _ h => h
  apply QVar.ext
  intro G _
  constructor
  · intro hg
    apply QVar.fg
    intro U hu
    exact ext_sub_right (T := (betweenQ B D).holds)
      (fun _ _ h => approx_of h) (to_factor pD h' U (QVar.sg hg U))
  · intro hg
    apply QVar.fg
    intro U hu
    apply from_factor hne h
    let E := betweenQ B D
    have ha : A (res E U) := (ext_res_iff (B := E)).mp (QVar.sg hg U)
    have hs := det (U ⧸ res E U) (res_quot E U)
    refine ⟨_, _, QuotientGroup.mk' (res E U), ?_, hs⟩
    rwa [QuotientGroup.ker_mk']

end K855


import K419.Support

namespace K419
open Group
variable {G H : Type*} [Group G] [Group H]

theorem fgImage (U : Subgroup G) (hu : U.FG) (f : G →* H) : (U.map f).FG := by
  have : Group.FG U := hu
  exact Group.fg_of_surjective (f.subgroupMap_surjective U)

theorem finiteSub (h : LF G) (S : Subgroup G) : LF S := by
  intro K hk
  have := h _ (fgImage K hk S.subtype)
  exact Finite.of_injective _ (S.subtype.subgroupMap_injective K S.subtype_injective)

theorem prodEmbed (U : Subgroup (G × H)) :
    Function.Injective (((MonoidHom.fst G H).subgroupMap U).prod
      ((MonoidHom.snd G H).subgroupMap U)) := by
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
    (congrArg Subtype.val (congrArg Prod.snd h)))

theorem finiteProd (g : LF G) (h : LF H) : LF (G × H) := by
  intro U hu
  have := g _ (fgImage U hu (MonoidHom.fst G H))
  have := h _ (fgImage U hu (MonoidHom.snd G H))
  exact Finite.of_injective _ (prodEmbed U)

theorem solubleProd (g : LS G) (h : LS H) : LS (G × H) := by
  intro U hu
  have := g _ (fgImage U hu (MonoidHom.fst G H))
  have := h _ (fgImage U hu (MonoidHom.snd G H))
  exact isSolvable_of_isSolvable_injective (prodEmbed U)

theorem solubleInj (h : LS H) (f : G →* H) (hf : Function.Injective f) : LS G := by
  intro U hu
  have := h _ (fgImage U hu f)
  exact isSolvable_of_isSolvable_injective (f.subgroupMap_injective U hf)

theorem solubleSurj (g : LS G) (f : G →* H) (hf : Function.Surjective f) : LS H := by
  classical
  intro U hu
  obtain ⟨S, rfl, hs⟩ := (Subgroup.fg_iff U).mp hu
  obtain ⟨l, hl⟩ := hf.hasRightInverse
  let V := Subgroup.closure (l '' S)
  have := g V ((Subgroup.fg_iff V).mpr ⟨_, rfl, hs.image l⟩)
  have h : V.map f = Subgroup.closure S := by
    rw [f.map_closure, Set.image_image, show (fun x => f (l x)) = id from funext hl, Set.image_id]
  rw [← h]
  exact isSolvable_of_surjective (f.subgroupMap_surjective V)

/-- Maximality fills all fibres over the projected subgroup. -/
theorem productForm (h : LS H) {U : Subgroup (G × H)} (hu : MLS U) :
    ∃ M : Subgroup G, LS M ∧ Nonempty (U ≃* M × H) := by
  let f := MonoidHom.fst G H
  let M := U.map f
  have hm : LS M := solubleSurj hu.1 _ (f.subgroupMap_surjective U)
  let V := M.prod (⊤ : Subgroup H)
  let e : V ≃* M × H := (M.prodEquiv ⊤).trans
    (MulEquiv.prodCongr (MulEquiv.refl M) Subgroup.topEquiv)
  have huv : U ≤ V := fun x hx => ⟨⟨x, hx, rfl⟩, trivial⟩
  have he : U = V := le_antisymm huv
    (hu.2 V huv (solubleInj (solubleProd hm h) e.toMonoidHom e.injective))
  exact ⟨M, hm, ⟨(MulEquiv.subgroupCongr he).trans e⟩⟩

end K419

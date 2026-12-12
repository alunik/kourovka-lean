import K855.Basic
noncomputable section
namespace K855
universe u v
open scoped Classical
variable {G H K : Type u} [Group G] [Group H] [Group K] {A B D : QVar.{u}}

theorem QVar.sub (h : A H) (f : G →* H) (hi : Function.Injective f) : A G := by
  apply A.local_closed
  intro s
  exact ⟨H, inferInstance, h, f, hi.injOn, fun a _ b _ _ => map_mul f a b⟩

theorem QVar.sg (h : A G) (U : Subgroup G) : A U :=
  QVar.sub h U.subtype U.subtype_injective

theorem QVar.triv [Subsingleton G] (A : QVar.{u}) : A G :=
  QVar.sub A.unit (1 : G →* ULift.{u} Unit) (fun _ _ _ => Subsingleton.elim ..)

theorem QVar.fg (h : ∀ U : Subgroup G, Group.FG U → A U) : A G := by
  apply A.local_closed
  intro s
  let U := Subgroup.closure (s : Set G)
  have hU : Group.FG U := by unfold U; infer_instance
  let f : G → U := fun x => if hx : x ∈ U then ⟨x,hx⟩ else 1
  have e (x) (hx : x ∈ s) : (f x : G) = x := by
    have hx' : x ∈ U := Subgroup.subset_closure hx
    simp [f, hx']
  exact ⟨U, inferInstance, h U hU, f,
    fun a ha b hb hab => (e a ha).symm.trans (by rw [hab, e b hb]),
    fun a ha b hb hc => Subtype.ext (by rw [Subgroup.coe_mul, e _ hc, e _ ha, e _ hb])⟩

theorem sclass_sub (h : SClass B D H) (f : G →* H) (hi : Function.Injective f) :
    SClass B D G := by
  obtain ⟨Y, _, g, hy, hg, hr⟩ := h
  exact ⟨Y, inferInstance, g.comp f, hy, hg.comp hi, fun x => hr (f x)⟩

theorem sclass_pair (hG : SClass B D G) (hH : SClass B D H) : SClass B D (G × H) := by
  obtain ⟨X, _, f, hx, hf, hr⟩ := hG
  obtain ⟨Y, _, g, hy, hg, hs⟩ := hH
  refine ⟨X × Y, inferInstance, f.prodMap g, B.pair hx hy, ?_, ?_⟩
  · exact fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e))
  · intro x
    simpa [Prod.map] using (res D (X × Y)).mul_mem (res_map (MonoidHom.inl X Y) (hr x.1))
      (res_map (MonoidHom.inr X Y) (hs x.2))


theorem approx_pair (hG : Approx (SClass B D) G) (hH : Approx (SClass B D) H) :
    Approx (SClass B D) (G × H) := by
  intro s
  obtain ⟨X, _, hx, f, fi, fm⟩ := hG (s.image Prod.fst)
  obtain ⟨Y, _, hy, g, gi, gm⟩ := hH (s.image Prod.snd)
  refine ⟨X × Y, inferInstance, sclass_pair hx hy, Prod.map f g, ?_, ?_⟩
  · intro a ha b hb e
    exact Prod.ext (fi (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
      (congrArg Prod.fst e)) (gi (Finset.mem_image_of_mem _ ha)
      (Finset.mem_image_of_mem _ hb) (congrArg Prod.snd e))
  · intro a ha b hb hc
    exact Prod.ext (fm _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      (Finset.mem_image_of_mem Prod.fst hc)) (gm _ (Finset.mem_image_of_mem _ ha)
      _ (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem Prod.snd hc))


theorem QVar.of_sep (h : ∀ x y : G, x ≠ y →
    ∃ (Y : Type u) (_ : Group Y) (f : G →* Y), A Y ∧ f x ≠ f y) : A G := by
  have aux (t : Finset (G × G)) : ∃ (Y : Type u) (_ : Group Y) (f : G →* Y),
      A Y ∧ ∀ p ∈ t, p.1 ≠ p.2 → f p.1 ≠ f p.2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_, _, 1, A.unit, by simp⟩
    | @insert p t _ ih =>
      obtain ⟨Y, _, f, hy, hf⟩ := ih
      by_cases e : p.1 = p.2
      · exact ⟨Y, _, f, hy, by
          intro a ha hne
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact (hne e).elim
          · exact hf a ha hne⟩
      obtain ⟨Z, _, g, hz, hg⟩ := h _ _ e
      refine ⟨Y × Z, _, f.prod g, A.pair hy hz, ?_⟩
      intro a ha ne eq
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hg (congrArg Prod.snd eq)
      · exact hf a ha ne (congrArg Prod.fst eq)
  apply A.local_closed
  intro s
  obtain ⟨Y, _, f, hy, hf⟩ := aux (s ×ˢ s)
  exact ⟨Y, _, hy, f, fun x hx y hy' e => by
    by_contra ne
    exact hf (x,y) (Finset.mem_product.mpr ⟨hx,hy'⟩) ne e, fun a _ b _ _ => map_mul f a b⟩


theorem res_quot (A : QVar.{u}) (G : Type u) [Group G] : A (G ⧸ res A G) := by
  apply QVar.of_sep
  intro x y ne
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (res A G) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (res A G) y
  have hn : a⁻¹ * b ∉ res A G := fun h => ne (QuotientGroup.eq.mpr h)
  rw [mem_res] at hn
  push Not at hn
  obtain ⟨Y, _, hY, f, hf⟩ := hn
  refine ⟨Y, _, QuotientGroup.lift _ f (fun x hx => mem_res.mp hx Y hY f), hY, ?_⟩
  change f a ≠ f b
  intro e
  exact hf (by rw [map_mul, map_inv, e, inv_mul_cancel])

theorem QVar.pi {ι : Type u} {F : ι → Type u} [∀ i, Group (F i)]
    (h : ∀ i, A (F i)) : A ((i : ι) → F i) := by
  apply QVar.of_sep
  intro x y ne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  exact ⟨F i, _, Pi.evalMonoidHom F i, h i, hi⟩

theorem ext_wreath_aux {S : Cls.{u}} (hX : A G) (hY : S H) : Ext A S (G ≀ᵣ H) := by
  let f := (RegularWreathProduct.rightHom : G ≀ᵣ H →* H)
  refine ⟨H, _, f, ?_, hY⟩
  let g : f.ker →* (H → G) :=
    { toFun := fun x => x.1.left
      map_one' := rfl
      map_mul' := by
        intro x y
        have h : x.1.right = 1 := x.property
        simp [h] }
  apply QVar.sub (QVar.pi (fun _ : H => hX)) g
  intro a b e
  exact Subtype.ext (RegularWreathProduct.ext e
    ((show a.1.right = 1 from a.property).trans (show b.1.right = 1 from b.property).symm))


theorem ext_wreath (hX : A G) (hY : B H) : Ext A B (G ≀ᵣ H) :=
  ext_wreath_aux hX hY

end K855


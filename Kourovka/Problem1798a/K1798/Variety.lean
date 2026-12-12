import K1798.Statement

namespace K1798
universe u
variable {G H Q : Type u} [Group G] [Group H] [Group Q]

theorem InVar.self (G : Type u) [Group G] : InVar G G := fun _ _ h => h

theorem InVar.sub (h : InVar G H) (S : Subgroup H) : InVar G S := by
  intro n w hw f
  apply Subtype.ext
  exact h n w hw (S.subtype.comp f)

theorem InVar.square (h : InVar G H) : InVar G (H × H) := by
  intro n w hw f
  exact Prod.ext (h n w hw ((MonoidHom.fst H H).comp f))
    (h n w hw ((MonoidHom.snd H H).comp f))

theorem InVar.power (G : Type u) [Group G] : InVar G (G → G) := by
  intro n w hw f
  funext x
  exact hw ((Pi.evalMonoidHom (fun _ : G => G) x).comp f)

theorem InVar.image (h : InVar G H) (p : H →* Q) (hp : Function.Surjective p) :
    InVar G Q := by
  intro n w hw f
  choose a ha using fun i : Fin n => hp (f (FreeGroup.of i))
  have he : p.comp (FreeGroup.lift a) = f := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ha]
  rw [← he, MonoidHom.comp_apply, h n w hw _, map_one]

theorem fg_countable (H : Type u) [Group H] [Group.FG H] : Countable H := by
  obtain ⟨α, _, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG H)
  exact hp.countable

theorem fg_homs_countable (H Q : Type u) [Group H] [Group Q] [Group.FG H] [Group.FG Q] :
    Countable (H →* Q) := by
  obtain ⟨α, _, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG H)
  let : Countable Q := fg_countable Q
  let F : (H →* Q) → (α → Q) := fun f a => f (p (FreeGroup.of a))
  have inj : Function.Injective F := by
    intro f g h
    have he : f.comp p = g.comp p :=
      FreeGroup.ext_hom _ _ (fun a => congrFun h a)
    ext x
    obtain ⟨a, rfl⟩ := hp x
    exact DFunLike.congr_fun he a
  exact inj.countable

theorem SmallVar.normal_count [Group.FG H] (hs : SmallVar G) (h : InVar G H) :
    Countable {D : Subgroup H // D.Normal} := by
  classical
  obtain ⟨T, inst, hT, hrep⟩ := hs
  let : ∀ i, Group (T i) := inst
  let : ∀ i, Group.FG (T i) := fun i => (hT i).1
  let : ∀ i, Countable (H →* T i) := fun i => fg_homs_countable H (T i)
  let F : (Σ i, H →* T i) → {D : Subgroup H // D.Normal} :=
    fun f => ⟨f.2.ker, inferInstance⟩
  have surj : Function.Surjective F := by
    rintro ⟨D, hD⟩
    let : D.Normal := hD
    obtain ⟨i, ⟨e⟩⟩ := hrep (H ⧸ D)
      (h.image (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D))
    refine ⟨⟨i, e.toMonoidHom.comp (QuotientGroup.mk' D)⟩, Subtype.ext ?_⟩
    change (e.toMonoidHom.comp (QuotientGroup.mk' D)).ker = D
    ext x
    change e (QuotientGroup.mk' D x) = 1 ↔ x ∈ D
    rw [e.map_eq_one_iff, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact surj.countable

end K1798

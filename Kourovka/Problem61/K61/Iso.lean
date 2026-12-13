import K61.Defs

/-! Isomorphisms of groups presented by directed covers of finite subgroups. -/

namespace K61

universe u v

variable {G : Type u} {T : Type v} [Group G] [Group T]

/-- A finite set of elements of a covered group lies in a single stage. -/
theorem cover_finite {D : Set (Subgroup G)} (hD : Cover D) {s : Set G} (hs : s.Finite) :
    ∃ H ∈ D, s ⊆ (H : Set G) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      obtain ⟨H, hH, _⟩ := hD.2.1 1
      exact ⟨H, hH, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
      obtain ⟨H, hH, hsH⟩ := ih
      obtain ⟨K, hK, hxK⟩ := hD.2.1 x
      obtain ⟨L, hL, i, j⟩ := hD.2.2 H hH K hK
      exact ⟨L, hL, Set.insert_subset (j hxK) (fun _ hy => i (hsH hy))⟩

/-- The source stages embed compatibly into target stages, and their images
are cofinal among the target stages. No map on the whole group is assumed. -/
def Compatible (D : Set (Subgroup G)) (E : Set (Subgroup T)) : Prop :=
  ∃ f : ∀ H : D, H.val →* T,
    (∀ H, Function.Injective (f H)) ∧
    (∀ H, ∃ K ∈ E, (f H).range ≤ K) ∧
    (∀ (H K : D) (i : H.val ≤ K.val) (x : H.val), f K (Subgroup.inclusion i x) = f H x) ∧
    (∀ K ∈ E, ∃ H : D, K ≤ (f H).range)

/-- A compatible family of stage embeddings determines an isomorphism,
and every isomorphism restricts to such a family. -/
theorem iso_iff_compatible {D : Set (Subgroup G)} {E : Set (Subgroup T)}
    (hD : Cover D) (hE : Cover E) : Nonempty (G ≃* T) ↔ Compatible D E := by
  constructor
  · rintro ⟨e⟩
    let f : ∀ H : D, H.val →* T := fun H => e.toMonoidHom.comp H.val.subtype
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ h => Subtype.ext (e.injective h)
    · intro H
      obtain ⟨K, hK, h⟩ := cover_finite hE ((hD.1 H.val H.property).image e)
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact h ⟨x.val, x.property, rfl⟩
    · intro H K i x
      rfl
    · intro K hK
      obtain ⟨H, hH, h⟩ := cover_finite hD ((hE.1 K hK).image e.symm)
      refine ⟨⟨H, hH⟩, ?_⟩
      intro y hy
      exact ⟨⟨e.symm y, h ⟨y, hy, rfl⟩⟩, e.apply_symm_apply y⟩
  · rintro ⟨f, hinj, -, agree, cofinal⟩
    have mem_stage (x : G) : ∃ H : D, x ∈ H.val := by
      obtain ⟨H, hH, hx⟩ := hD.2.1 x
      exact ⟨⟨H, hH⟩, hx⟩
    choose S hS using mem_stage
    let F : G → T := fun x => f (S x) ⟨x, hS x⟩
    have restrict (H : D) (x : G) (hx : x ∈ H.val) : F x = f H ⟨x, hx⟩ := by
      obtain ⟨L, hL, i, j⟩ := hD.2.2 _ (S x).property _ H.property
      unfold F
      rw [← agree (S x) ⟨L, hL⟩ i, ← agree H ⟨L, hL⟩ j]
      rfl
    have common (x y : G) : ∃ H : D, x ∈ H.val ∧ y ∈ H.val := by
      obtain ⟨L, hL, i, j⟩ := hD.2.2 _ (S x).property _ (S y).property
      exact ⟨⟨L, hL⟩, i (hS x), j (hS y)⟩
    let φ : G →* T :=
      { toFun := F
        map_one' := (f (S 1)).map_one
        map_mul' := by
          intro x y
          obtain ⟨H, hx, hy⟩ := common x y
          rw [restrict H (x * y) (H.val.mul_mem hx hy), restrict H x hx, restrict H y hy]
          exact (f H).map_mul ⟨x, hx⟩ ⟨y, hy⟩ }
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · intro x y h
      obtain ⟨H, hx, hy⟩ := common x y
      change F x = F y at h
      rw [restrict H x hx, restrict H y hy] at h
      exact congrArg Subtype.val (hinj H h)
    · intro y
      obtain ⟨K, hK, hy⟩ := hE.2.1 y
      obtain ⟨H, h⟩ := cofinal K hK
      obtain ⟨x, rfl⟩ := h hy
      exact ⟨x.val, restrict H x.val x.property⟩

end K61

import K61.Limit

namespace K61
universe u

private theorem inclusion_diag {G : Type u} [Group G] {H K : Subgroup G}
    (d : Diag H K) : Diag (Subgroup.inclusion d.1).range ⊤ := by
  apply (diag_map_iff K.subtype K.subtype_injective _ _).mp
  have src : (Subgroup.inclusion d.1).range.map K.subtype = H := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact y.property
    · intro hx
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have tgt : (⊤ : Subgroup K).map K.subtype = K := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  rwa [src, tgt]

/-- Every group in 6.1 is isomorphic to an actual direct limit with the
finite-table rule on the transition maps. No subgroup of the output
group occurs in the specification of those maps. -/
theorem realize (G : Type u) [Group G] (hl : LocFin G) (hw : Weak G) :
    ∃ ι : Type u, ∃ _ : PartialOrder ι, ∃ _ : IsDirectedOrder ι, ∃ _ : Nonempty ι,
    ∃ F : ι → Type u, ∃ _ : ∀ i, Group (F i),
    ∃ f : ∀ i j, i ≤ j → F i →* F j, ∃ _ : DirectedSystem F (f · · ·),
      (∀ i, Finite (F i)) ∧
      (∀ i j h, Function.Injective (f i j h)) ∧
      (∀ i, ∃ j, ∃ h : i ≤ j, Diag (f i j h).range ⊤) ∧
      Nonempty (DirectLimit F f ≃* G) := by
  obtain ⟨D, hc, hd⟩ := (classification G).mp ⟨hl, hw⟩
  let _ : Nonempty D := by
    obtain ⟨H, hH, _⟩ := hc.2.1 1
    exact ⟨⟨H, hH⟩⟩
  let _ : IsDirectedOrder D := by
    constructor
    intro H K
    obtain ⟨L, hL, i, j⟩ := hc.2.2 H H.property K K.property
    exact ⟨⟨L, hL⟩, i, j⟩
  let F : D → Type u := fun H => H.val
  let f : ∀ H K : D, H ≤ K → F H →* F K := fun _ _ h => Subgroup.inclusion h
  let _ : DirectedSystem F (f · · ·) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  refine ⟨D, inferInstance, inferInstance, inferInstance, F, inferInstance, f,
    inferInstance, fun i => hc.1 _ i.property, fun _ _ h => Subgroup.inclusion_injective h, ?_, ?_⟩
  · intro i
    obtain ⟨K, hK, d⟩ := hd _ i.property
    exact ⟨⟨K, hK⟩, d.1, inclusion_diag d⟩
  · let g : ∀ H : D, F H →* G := fun H => H.val.subtype
    have agree : ∀ i j h x, g i x = g j (f i j h x) := fun _ _ _ _ => rfl
    let φ : DirectLimit F f →* G :=
      { toFun := DirectLimit.lift f (fun i => g i) agree
        map_one' := DirectLimit.lift_one (f := f) g agree
        map_mul' := DirectLimit.lift_mul (f := f) g agree }
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · exact DirectLimit.lift_injective f (fun i => g i) agree
        (fun i => i.val.subtype_injective)
    · intro x
      obtain ⟨H, hH, hx⟩ := hc.2.1 x
      exact ⟨⟦⟨⟨H, hH⟩, ⟨x, hx⟩⟩⟧, rfl⟩

end K61

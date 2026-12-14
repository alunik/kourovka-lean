import K225.Compact
import K225.Hull
import K225.Replace

/-! The one-subgroup criterion for finiteness of the two-sided order space. -/
set_option autoImplicit false
namespace K225
variable {G : Type*} [Group G]

/-- For every positive element extract an entire member of the test family. -/
theorem piece_through {P : Set G} (hp : Cone P) {t : G} (ht : t ∈ P) :
    ∃ D ∈ pieces G, t ∈ D ∧ D ⊆ P := by
  classical
  let r := fun a b : G => a⁻¹ * b ∈ P
  have hr : r ∈ orders G := cone_to_order hp
  let : IsStrictTotalOrder G r := hr.1
  let : LinearOrder G := linearOrderOfSTO r
  let : MulLeftMono G := ⟨by
    intro c a b h
    rcases h.eq_or_lt with he | hl
    · rw [he]
    · exact le_of_lt (show c * a < c * b from hr.2.1 a b c hl)⟩
  let : MulRightMono G := ⟨by
    intro c a b h
    rcases h.eq_or_lt with he | hl
    · rw [he]
    · exact le_of_lt (show a * c < b * c from hr.2.2 a b c hl)⟩
  have he : {x : G | 1 < x} = P := by
    ext x
    change (1 : G)⁻¹ * x ∈ P ↔ x ∈ P
    simp
  have hpos : 1 < t := show t ∈ {x : G | 1 < x} from by rwa [he]
  obtain ⟨f, hf, hmem, hsub⟩ := hull_character hpos
  have hc := hull_compat hpos
  rw [he] at hc hsub
  exact ⟨_, ⟨hull hpos, f, (test_iff _).mpr ⟨P, hp, hc⟩, hf, rfl⟩, hmem, hsub⟩

theorem differences (G : Type*) [Group G] :
    pieces G ⊆ Set.image2 (fun A B : Set G => A \ B)
      {P : Set G | Cone P} {P : Set G | Cone P} := by
  rintro _ ⟨H, f, htest, he, rfl⟩
  obtain ⟨P, hp, hc⟩ := (test_iff H).mp htest
  obtain ⟨A, B, ha, hb, hab⟩ := replace_piece hp hc he
  exact Set.mem_image2.mpr ⟨A, ha, B, hb, hab.symm⟩

theorem unions (G : Type*) [Group G] :
    {P : Set G | Cone P} ⊆ Set.sUnion '' (𝒫 (pieces G)) := by
  intro P hp
  refine ⟨{D | D ∈ pieces G ∧ D ⊆ P}, fun _ hd => hd.1, ?_⟩
  ext x
  constructor
  · rintro ⟨D, ⟨_, hd⟩, hx⟩
    exact hd hx
  · intro hx
    obtain ⟨D, hd, hmem, hsub⟩ := piece_through hp hx
    exact ⟨D, ⟨hd, hsub⟩, hmem⟩

/-- Fuchs's question, including the convention that requires at least one order. -/
theorem kourovka_2_25a (G : Type*) [Group G] :
    ((orders G).Finite ↔ (pieces G).Finite) ∧
    (((orders G).Nonempty ∧ (orders G).Finite) ↔
      (test (⊤ : Subgroup G) ∧ (pieces G).Finite)) := by
  have hfin : (orders G).Finite ↔ (pieces G).Finite := by
    rw [(orders_cones G).1]
    exact ⟨fun h => (Set.Finite.image2 _ h h).subset (differences G),
      fun h => (h.powerset.image Set.sUnion).subset (unions G)⟩
  refine ⟨hfin, and_congr ?_ hfin⟩
  rw [(orders_cones G).2, test_iff]
  constructor
  · rintro ⟨P, hp⟩
    exact ⟨P, hp, fun x _ ho => False.elim (ho (Subgroup.mem_top x))⟩
  · rintro ⟨P, hp, _⟩
    exact ⟨P, hp⟩

end K225

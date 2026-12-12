import K855.EnlargeCore

noncomputable section
namespace K855.Enlarge
open scoped Classical
open RegularWreathProduct
universe u
variable {U X Y P : Type u} [Group U] [Group X] [Group Y] [Group P]

/-- Copy the full auxiliary wreath product onto one slice. The auxiliary
top moves only the second coordinate, preserving this slice. -/
def sliceW (y : Y) : (X ≀ᵣ P) →* (X ≀ᵣ (Y × P)) :=
  MonoidHom.mk' (fun w => ⟨fun q => if q.1 = y then w.left q.2 else 1, (1, w.right)⟩) (by
    intro w v
    apply RegularWreathProduct.ext
    · funext q
      rcases q with ⟨z, p⟩
      by_cases h : z = y <;> simp [h]
    · simp)

theorem finite_rows {D : QVar.{u}} (g : Y → P → X)
    (h : ∀ y, lamp (g y) ∈ res D (X ≀ᵣ P)) (F : Finset Y) :
    lamp (fun q : Y × P => if q.1 ∈ F then g q.1 q.2 else 1) ∈
      res D (X ≀ᵣ (Y × P)) := by
  induction F using Finset.induction_on with
  | empty =>
    convert (res D (X ≀ᵣ (Y × P))).one_mem using 1
    ext <;> simp [lamp]
  | @insert y F hy ih =>
    have hs := res_map (sliceW y) (h y)
    convert (res D _).mul_mem hs ih using 1
    apply RegularWreathProduct.ext
    · funext q
      rcases q with ⟨z,p⟩
      by_cases hz : z = y
      · subst z
        simp [lamp, sliceW, hy]
      · simp [lamp, sliceW, hz]
    · simp [lamp, sliceW]
      rfl

theorem finite_lamps [Finite U] {D : QVar.{u}} (i : U →* Y)
    (e : X →* (P → X)) (he : ∀ x, (⟨e x, 1⟩ : X ≀ᵣ P) ∈ res D (X ≀ᵣ P))
    (a : U → X) :
    lamp (spread i e a) ∈ res D (X ≀ᵣ (Y × P)) := by
  let F := (Set.finite_range i).toFinset
  have h := finite_rows (D := D) (fun y => e (place i a y))
    (fun y => he _) F
  convert h using 1
  congr 1
  funext q
  rcases q with ⟨y,p⟩
  by_cases hy : ∃ u, i u = y
  · simp [F, Set.mem_range, hy, spread]
  · simp [F, Set.mem_range, hy, spread, place_off i a hy]

end K855.Enlarge

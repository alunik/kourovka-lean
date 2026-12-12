import K855.EnlargeCore
import K855.EnlargeMatch

/-!
Hall's theorem gives an injection into the auxiliary coordinates missing 1,
with only finitely many possible translations. Partition the rows by these
translations. Every homomorphism into a member of D identifies each part
with its translate, so it kills the rows indexed by omitted coordinates.
Copying the same lamp on all those rows gives the desired embedding.
-/
noncomputable section
namespace K855.Enlarge
open scoped Classical
open RegularWreathProduct
universe u
variable {U X Y T : Type u} [Group U] [Group X] [Group Y] [Group T]

/-- A full copy of the lamp function at each of the selected coordinates. -/
def rows (a : Y → X) (S : Set Y) : X ≀ᵣ (Y × Y) :=
  ⟨fun q => if q.2 ∈ S then a q.1 else 1, 1⟩

theorem rows_union (a : Y → X) {S R : Set Y} (h : Disjoint S R) :
    rows a (S ∪ R) = rows a S * rows a R := by
  apply RegularWreathProduct.ext
  · funext q
    by_cases hq : q.2 ∈ S
    · have hq' := Set.disjoint_left.mp h hq
      simp [rows, hq, hq']
    · simp [rows, hq]
  · simp [rows]

theorem rows_move {D : QVar.{u}} (a : Y → X) {S R : Set Y} {z : Y}
    (hz : z ∈ res D Y) (h : ∀ y, y ∈ R ↔ z⁻¹ * y ∈ S)
    (ht : D T) (g : (X ≀ᵣ (Y × Y)) →* T) : g (rows a S) = g (rows a R) := by
  let b : X ≀ᵣ (Y × Y) := inl (1, z)
  have hb : b ∈ res D (X ≀ᵣ (Y × Y)) :=
    res_map ((inl : (Y × Y) →* (X ≀ᵣ (Y × Y))).comp (MonoidHom.inr Y Y)) hz
  have hgb : g b = 1 := mem_res.mp hb T ht g
  have hm : b * rows a S = rows a R * b := by
    apply RegularWreathProduct.ext
    · funext q
      simp [b, rows, h]
    · simp [b, rows]
  simpa only [map_mul, hgb, one_mul, mul_one] using congrArg g hm

def selected (p c : U → Y) (F : Finset Y) : Set Y :=
  {y | ∃ u, c u ∈ F ∧ p u = y}

omit [Group U] in
theorem rows_insert (a : Y → X) {p c : U → Y} (hp : Function.Injective p)
    {F : Finset Y} {s : Y} (hs : s ∉ F) :
    rows a (selected p c (insert s F)) =
      rows a (selected p c {s}) * rows a (selected p c F) := by
  have h : selected p c (insert s F) = selected p c {s} ∪ selected p c F := by
    ext y
    simp only [selected, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_union]
    grind
  rw [h]
  apply rows_union
  rw [Set.disjoint_left]
  rintro y ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have := hp he
  subst v
  rw [Finset.mem_singleton.mp hu] at hv
  exact hs hv

theorem rows_shift {D : QVar.{u}} (a : Y → X) (i : U →* Y)
    (hi : Function.Injective i) (hr : ∀ u, i u ∈ res D Y)
    (L : Finset U) (φ c : U → U) (hφ : Function.Injective φ)
    (hc : ∀ u, c u ∈ L) (he : ∀ u, φ u = c u * u)
    (ht : D T) (g : (X ≀ᵣ (Y × Y)) →* T) :
    g (rows a (Set.range i)) = g (rows a (Set.range (i ∘ φ))) := by
  let d := i ∘ c
  have eq (F : Finset Y) :
      g (rows a (selected i d F)) = g (rows a (selected (i ∘ φ) d F)) := by
    induction F using Finset.induction_on with
    | empty => simp [selected]
    | @insert s F hs ih =>
      rw [rows_insert a hi hs, rows_insert a (hi.comp hφ) hs, map_mul, map_mul, ih]
      by_cases h : ∃ u, i u = s
      · obtain ⟨v, rfl⟩ := h
        congr 1
        apply rows_move a (hr v) _ ht g
        intro y
        simp only [selected, Set.mem_ofPred_eq, Finset.mem_singleton]
        apply exists_congr
        intro u
        refine and_congr_right fun hv => ?_
        change i (c u) = i v at hv
        rw [Function.comp_apply, he, map_mul, hv]
        exact (eq_inv_mul_iff_mul_eq).symm
      · have hzero : ∀ p : U → Y, selected p d {s} = ∅ := by
          intro p
          ext y
          simp only [selected, Set.mem_ofPred_eq, Finset.mem_singleton, Set.notMem_empty,
            iff_false]
          rintro ⟨u, hu, _⟩
          exact h ⟨c u, hu⟩
        rw [hzero, hzero]
  have hall (p : U → Y) : selected p d (L.image i) = Set.range p := by
    ext y
    have ha (u : U) : d u ∈ L.image i := Finset.mem_image.mpr ⟨c u, hc u, rfl⟩
    simp [selected, Set.mem_range, ha]
  simpa only [hall] using eq (L.image i)

/-- Copy the lamps at every omitted site. The identity is an omitted site,
so this retains the whole function. -/
theorem infinite_lamps [Group.FG U] [Infinite U] {D : QVar.{u}}
    (i : U →* Y) (hi : Function.Injective i) (hr : ∀ u, i u ∈ res D Y) :
    ∃ e : X →* (Y → X), Function.Injective e ∧
      ∀ a : U → X, lamp (spread i e a) ∈ res D (X ≀ᵣ (Y × Y)) := by
  obtain ⟨L, φ, c, hφ, hmiss, hc, he⟩ := shift_exists U
  let S := Set.range i
  let R := Set.range (i ∘ φ)
  let M := S \ R
  have hm : (1 : Y) ∈ M := by
    refine ⟨⟨1, map_one i⟩, ?_⟩
    rintro ⟨u, hu⟩
    exact hmiss u (hi (hu.trans (map_one i).symm))
  let e : X →* (Y → X) := MonoidHom.mk' (fun x y => if y ∈ M then x else 1) (by
    intro x z
    funext y
    by_cases hy : y ∈ M <;> simp [hy])
  refine ⟨e, ?_, ?_⟩
  · intro x z hxz
    simpa [e, hm] using congrFun hxz 1
  intro a
  apply mem_res.mpr
  intro T _ ht g
  let b := place i a
  have hrS : R ⊆ S := by
    rintro _ ⟨u, rfl⟩
    exact ⟨φ u, rfl⟩
  have hu : M ∪ R = S := Set.sdiff_union_of_subset hrS
  have hsplit : rows b S = rows b M * rows b R := by
    exact congrArg (rows b) hu.symm |>.trans (rows_union b Set.disjoint_sdiff_left)
  have h : g (rows b S) = g (rows b R) := rows_shift b i hi hr L φ c hφ hc he ht g
  rw [hsplit, map_mul] at h
  have hlamp : lamp (spread i e a) = rows b M := by
    apply RegularWreathProduct.ext
    · funext q
      by_cases hq : q.2 ∈ M <;> simp [lamp, spread, e, rows, b, hq]
    · rfl
  rw [hlamp]
  exact mul_right_cancel (h.trans (one_mul _).symm)

end K855.Enlarge

import K2179.Stages
import K2179.Interpolation

/-! Finite tests for the extra generator of a stage.

For a dyadic argument, the unit letter either has a constant value or
asks its parameter for a single value at a boundary address. The union
of all the addresses is finite and can be used for every tested tile.
In particular two units in the same tile receive a common parameter.
-/
namespace K2179.Tests
open K2179.Stages (Grid Values)
open K2179.Units (Parameter cell)
open K2179.Split (Boundary mirror value dyadic_iff)
open K2179.Insert (X Pair)
open K2179.Charts (dyad)
noncomputable section

def owner (G : Grid) (y : ℝ) : ℤ := G.tile ⌊y⌋

def touched (G : Grid) (Y : Set ℝ) : Set ℤ := owner G '' Y

theorem finite_touched (G : Grid) {Y : Set ℝ} (hY : Y.Finite) :
    (touched G Y).Finite := hY.image _

/-- Use the unit on the right at an integer endpoint. -/
theorem address (G : Grid) {y : ℝ} (hy : y ∈ dyad) :
    ∃ x, Boundary x ∧ y = cell ⌊y⌋ (G.pos ⌊y⌋) x := by
  have mem : y - (⌊y⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le y), by linarith [Int.lt_floor_add_one y]⟩
  obtain ⟨z, hz⟩ := Split.value_onto mem
  have hz' : value z ∈ dyad := by
    rw [hz]
    exact dyad.sub_mem hy (by simp)
  have e : y = (⌊y⌋ : ℝ) + value z := by rw [hz, add_sub_cancel]
  cases G.pos ⌊y⌋ with
  | true => exact ⟨z, (dyadic_iff _).mp hz', e⟩
  | false =>
    have hm : value (mirror z) ∈ dyad := by
      rw [Split.value_mirror]
      exact dyad.sub_mem dyad.one_mem hz'
    exact ⟨mirror z, (dyadic_iff _).mp hm, by simpa [cell] using e⟩

theorem unit_test (L : Letters.Letter) {x : X} (hx : Boundary x) :
    ∃ t, Boundary t ∧ ∀ f g : Pair, (∀ b, f b t = g b t) →
      L.F f false x = L.F g false x := by
  rcases L.ok.family.calls false x with ⟨y, hy⟩ | ⟨s, u, v, z, rfl, hz⟩
  · exact ⟨x, hx, fun f g _ => (hy f).trans (hy g).symm⟩
  · have hz' : Boundary z :=
      (dyadic_iff _).mp ((Split.value_put_mem u z).mp ((dyadic_iff _).mpr hx))
    exact ⟨z, hz', fun f g h => by rw [hz f, hz g, h s]⟩

theorem point_test (G : Grid) {y : ℝ} (hy : y ∈ dyad) :
    ∃ t, Boundary t ∧ ∀ r q : Values,
      (∀ b, (r (owner G y)).val b t = (q (owner G y)).val b t) →
      G.extra r y = G.extra q y := by
  obtain ⟨x, hx, he⟩ := address G hy
  obtain ⟨t, ht, h⟩ := unit_test (G.letter ⌊y⌋) hx
  refine ⟨t, ht, ?_⟩
  intro r q heq
  rw [he, G.act, G.act]
  exact congrArg (cell ⌊y⌋ (G.pos ⌊y⌋)) (h _ _ heq)

/-- The argument list depends on the stage and points alone. -/
theorem tests (G : Grid) {Y : Set ℝ} (hY : Y.Finite) (hy : Y ⊆ dyad) :
    ∃ l : List X, (∀ x ∈ l, Boundary x) ∧ ∀ r q : Values,
      (∀ i ∈ touched G Y, ∀ b x, x ∈ l → (r i).val b x = (q i).val b x) →
      ∀ y ∈ Y, G.extra r y = G.extra q y := by
  classical
  let _ : Finite Y := hY.to_subtype
  choose t ht he using fun y : Y => point_test G (hy y.property)
  let R := Set.finite_range t
  let l := R.toFinset.toList
  have mem (x : X) : x ∈ l ↔ x ∈ Set.range t := by simp [l]
  refine ⟨l, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := (mem x).mp hx
    exact ht y
  · intro r q heq y hy'
    apply he ⟨y, hy'⟩ r q
    intro b
    exact heq (owner G y) ⟨y, hy', rfl⟩ b _ ((mem _).mpr ⟨⟨y, hy'⟩, rfl⟩)

theorem parameter (q : Parameter) (l : List X) (hl : ∀ x ∈ l, Boundary x) :
    ∃ r : Parameter, Insert.perm r.property ∈ Rotations.F ∧
      ∀ b x, x ∈ l → r.val b x = q.val b x := by
  obtain ⟨f, hf, h0, h1⟩ := Interpolation.interpolate_both q.property l l hl hl
  refine ⟨⟨Interpolation.pairOf f, Interpolation.pairOf_valid hf⟩, ?_, ?_⟩
  · have e : Insert.perm (Interpolation.pairOf_valid hf) = f := by
      apply Equiv.ext
      intro x
      rfl
    change Insert.perm (Interpolation.pairOf_valid hf) ∈ Rotations.F
    rw [e]
    exact hf
  · intro b
    cases b
    · exact h0
    · exact h1

theorem depends_on (G : Grid) {r q : Values} {Y : Set ℝ} (hy : Y ⊆ dyad)
    (h : ∀ i ∈ touched G Y, r i = q i) :
    ∀ y ∈ Y, G.extra r y = G.extra q y := by
  intro y hY
  obtain ⟨_, _, he⟩ := point_test G (hy hY)
  apply he r q
  intro b
  rw [h (owner G y) ⟨y, hY, rfl⟩]

/-- Replace only the parameters that the tests can see. -/
theorem finite_support (G : Grid) (q : Values) {Y : Set ℝ}
    (hY : Y.Finite) (hy : Y ⊆ dyad) :
    ∃ r : Values, (∀ i, Insert.perm (r i).property ∈ Rotations.F) ∧
      (∀ i, i ∉ touched G Y → r i = Units.empty) ∧
      ∀ y ∈ Y, G.extra r y = G.extra q y := by
  classical
  obtain ⟨l, hl, he⟩ := tests G hY hy
  choose v hv heq using fun i => parameter (q i) l hl
  let r : Values := fun i => if i ∈ touched G Y then v i else Units.empty
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ touched G Y
    · simpa only [r, ite_eq_left hi] using hv i
    · have ri : r i = Units.empty := ite_eq_right hi
      rw [ri]
      exact Rotations.F.one_mem
  · intro i hi
    exact ite_eq_right hi
  · apply he r q
    intro i hi
    have ri : r i = v i := ite_eq_left hi
    rw [ri]
    exact heq i

theorem interpolate (G : Grid) (q : Values) {Y : Set ℝ}
    (hY : Y.Finite) (hy : Y ⊆ dyad) :
    ∃ r : Values, (∀ i, Insert.perm (r i).property ∈ Rotations.F) ∧
      ∀ y ∈ Y, G.extra r y = G.extra q y := by
  obtain ⟨r, hr, _, eq⟩ := finite_support G q hY hy
  exact ⟨r, hr, eq⟩

theorem interpolate_finset (G : Grid) (q : Values) (Y : Finset ℝ)
    (hy : ∀ y ∈ Y, y ∈ dyad) :
    ∃ r : Values, (∀ i, Insert.perm (r i).property ∈ Rotations.F) ∧
      ∀ y ∈ Y, G.extra r y = G.extra q y :=
  interpolate G q Y.finite_toSet (fun y h => hy y h)

end
end K2179.Tests

#print axioms K2179.Tests.interpolate_finset
#print axioms K2179.Tests.finite_support
#print axioms K2179.Tests.depends_on

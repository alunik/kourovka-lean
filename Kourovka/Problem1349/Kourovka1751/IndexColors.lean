import Kourovka1751.Normal

noncomputable section
open Set
namespace K1751.Red
universe u

/-- Label a maximal independent set and its image. These two bits
separate the endpoints of each nontrivial edge of an injection. -/
theorem separateEdges {X : Type u} (f : X → X) (hinj : Function.Injective f) :
    ∃ c : X → Bool × Bool, ∀ x, f x ≠ x → c x ≠ c (f x) := by
  classical
  let S : Set (Set X) := {s | ∀ x ∈ s, f x ∉ s}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ s ∈ S, ∀ t ∈ c, t ⊆ s := by
    intro c hc h
    refine ⟨⋃₀ c, ?_, fun _ ht => Set.subset_sUnion_of_mem ht⟩
    intro x hx hfx
    obtain ⟨A,hA,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B,hB,hfx⟩ := Set.mem_sUnion.mp hfx
    rcases h.total hA hB with hAB | hBA
    · exact hc hB x (hAB hx) hfx
    · exact hc hA x hx (hBA hfx)
  obtain ⟨A,hA⟩ := zorn_subset S hchain
  refine ⟨fun x => (decide (x ∈ A), decide (x ∈ f '' A)), ?_⟩
  intro x hne he
  have e₁ : x ∈ A ↔ f x ∈ A := by simpa using congrArg Prod.fst he
  have e₂ : x ∈ f '' A ↔ f x ∈ f '' A := by simpa using congrArg Prod.snd he
  have hx : x ∉ A := fun h => hA.1 x h (e₁.mp h)
  have hfx : f x ∉ A := fun h => hx (e₁.mpr h)
  have hi : x ∉ f '' A := by
    intro h
    obtain ⟨y,hy,hyx⟩ := e₂.mp h
    exact hx (hinj hyx ▸ hy)
  apply hx
  apply hA.le_of_ge (y := insert x A) _ (Set.subset_insert x A)
  · exact Set.mem_insert _ _
  intro y hy hfy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact (Set.mem_insert_iff.mp hfy).elim hne hfx
  · exact (Set.mem_insert_iff.mp hfy).elim (fun e => hi ⟨y,hy,e⟩) (hA.1 y hy)

variable {G I : Type u} [Group G] [TopologicalSpace G] [LinearOrder I] [OrderBot I]
    {B : Subgroup G} (R : Ranks G I B)

theorem lowLeft (g h : G) (hh : R.r h < R.r g) : R.r (h * g) = R.r g := by
  rw [← R.inv (h * g), mul_inv_rev, NF.mul_low R g⁻¹ h⁻¹ (by simpa [R.inv] using hh), R.inv]

theorem highConj (g h : G) (hh : R.r h < R.r g) :
    R.r (h⁻¹ * g * h) = R.r g := by
  rw [mul_assoc, lowLeft R (g * h) h⁻¹ (by rw [R.inv, NF.mul_low R _ _ hh]; exact hh),
    NF.mul_low R _ _ hh]

/-- A left coset of the subgroup strictly below the chosen rank.
The empty set at the bottom rank is harmless. -/
def cell (d : I) (g : G) : Set G := {z | R.r (g⁻¹ * z) < d}

theorem cell_mul (d : I) (g h : G) (hh : R.r h < d) :
    cell R d (g * h) = cell R d g := by
  ext z
  change R.r ((g * h)⁻¹ * z) < d ↔ R.r (g⁻¹ * z) < d
  rw [mul_inv_rev, mul_assoc]
  constructor
  · intro hz
    have e := (R.mul h (h⁻¹ * (g⁻¹ * z))).trans_lt (max_lt hh hz)
    rwa [mul_inv_cancel_left] at e
  · intro hz
    exact (R.mul _ _).trans_lt (max_lt (by rwa [R.inv]) hz)

def shift (t : G) (A : Set G) : Set G := {x | t⁻¹ * x ∈ A}

omit [TopologicalSpace G] in
theorem shift_inj (t : G) : Function.Injective (shift t) := by
  intro A C he
  ext z
  have h : t * z ∈ shift t A ↔ t * z ∈ shift t C := by rw [he]
  simpa [shift] using h

theorem cell_shift (d : I) (t g : G) :
    cell R d (t * g) = shift t (cell R d g) := by
  ext z
  simp only [cell, shift, mem_ofPred_eq, mul_inv_rev, mul_assoc]

def observation (t g : G) := cell R (R.r (g⁻¹ * t * g)) g

theorem observe_low (t g h : G) (hh : R.r h < R.r (g⁻¹ * t * g)) :
    observation R t (g * h) = observation R t g := by
  have e : (g * h)⁻¹ * t * (g * h) = h⁻¹ * (g⁻¹ * t * g) * h := by group
  unfold observation
  rw [e, highConj R _ _ hh, cell_mul R _ _ _ hh]

/-- A single coloring works at every rank, including after independently
right multiplying the two endpoints by elements below that rank. -/
theorem pairColor (t : G) :
    ∃ c : G → Bool × Bool, ∀ g x y : G,
      R.r x < R.r (g⁻¹ * t * g) → R.r y < R.r (g⁻¹ * t * g) →
      c (g * x) ≠ c (t * g * y) := by
  obtain ⟨c,hc⟩ := separateEdges _ (shift_inj t)
  refine ⟨fun g => c (observation R t g), ?_⟩
  intro g x y hx hy
  have he : (t * g)⁻¹ * t * (t * g) = g⁻¹ * t * g := by group
  have hy' : R.r y < R.r ((t * g)⁻¹ * t * (t * g)) := by rwa [he]
  change c (observation R t (g * x)) ≠ c (observation R t (t * g * y))
  rw [observe_low R _ _ _ hx, observe_low R _ _ _ hy']
  unfold observation
  rw [he, cell_shift R]
  apply hc
  rw [← cell_shift R]
  intro hEq
  have hm : t * g ∈ cell R (R.r (g⁻¹ * t * g)) (t * g) := by
    change R.r ((t * g)⁻¹ * (t * g)) < _
    rw [inv_mul_cancel, NF.one]
    exact bot_le.trans_lt hx
  rw [hEq] at hm
  change R.r (g⁻¹ * (t * g)) < R.r (g⁻¹ * t * g) at hm
  exact (lt_irrefl _) (by rwa [← mul_assoc] at hm)

end K1751.Red

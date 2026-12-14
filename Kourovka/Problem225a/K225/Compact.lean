import K225.Defs

/-! The subgroup test and the correspondence between cones and strict bi-orders. -/

set_option autoImplicit false

namespace K225

open Filter

variable {G : Type*} [Group G]

/-- Reconstruct a strict two-sided order from its positive cone. -/
theorem cone_to_order {P : Set G} (hp : Cone P) :
    (fun a b : G => a⁻¹ * b ∈ P) ∈ orders G := by
  refine ⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ }, ?_, ?_⟩
  · intro a b hn hm
    by_contra h
    rcases hp.total (x := a⁻¹ * b) (mt inv_mul_eq_one.mp h) with hab | hba
    · exact hn hab
    · apply hm
      simpa using hba
  · intro a
    simpa using hp.one
  · intro a b c hab hbc
    simpa [mul_assoc] using hp.mul (x := a⁻¹ * b) (y := b⁻¹ * c) hab hbc
  · intro a b c hab
    simpa [mul_assoc] using hab
  · intro a b c hab
    simpa [MulAut.conj_apply, mul_assoc] using hp.conj c⁻¹ (x := a⁻¹ * b) hab

/-- Take a coordinatewise ultrafilter limit of the finite-test witnesses.
The filter contains each tail, so the sign condition holds at every nonidentity
element. All other rules are preserved by finite intersections. -/
theorem test_iff (H : Subgroup G) : test H ↔ ∃ P : Set G, Cone P ∧ Compatible P H := by
  classical
  constructor
  · intro ht
    choose S hS using fun F : Finset G => ht (F.erase 1) (by simp)
    let u := Ultrafilter.of (atTop : Filter (Finset G))
    let P : Set G := {x | ∀ᶠ F in (u : Filter (Finset G)), x ∈ S F}
    refine ⟨P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h
      obtain ⟨F, hF⟩ := Filter.Eventually.exists h
      exact (hS F).1 hF
    · intro x y hx hy
      exact Filter.Eventually.mono (Filter.Eventually.and hx hy)
        fun F h => (hS F).2.1 x h.1 y h.2
    · intro g x hx
      exact Filter.Eventually.mono hx fun F h => (hS F).2.2.1 g x h
    · intro x hx
      have hev : ∀ᶠ F in (u : Filter (Finset G)), x ∈ S F ∨ x⁻¹ ∈ S F := by
        apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
        filter_upwards [eventually_ge_atTop ({x} : Finset G)] with F hF
        exact (hS F).2.2.2.2 x (Finset.mem_erase.mpr ⟨hx, hF (by simp)⟩)
      exact Ultrafilter.eventually_or.mp hev
    · intro x hx xH h hh
      exact Filter.Eventually.mono hx fun F hF => (hS F).2.2.2.1 x hF xH h hh
  · rintro ⟨P, hP, hc⟩ F hF
    refine ⟨P, hP.one, fun _ hx _ hy => hP.mul hx hy, fun g _ hx => hP.conj g hx,
      hc, fun x hx => hP.total ?_⟩
    exact fun he => hF (he ▸ hx)

private def positive (r : G → G → Prop) : Set G := {x | r 1 x}

private def relation (P : Set G) (a b : G) : Prop := a⁻¹ * b ∈ P

private theorem cone_positive {r : G → G → Prop} (hr : r ∈ orders G) :
    Cone (positive r) := by
  obtain ⟨ho, hl, hr⟩ := hr
  constructor
  · exact ho.irrefl 1
  · intro x y hx hy
    apply ho.trans 1 x (x * y) hx
    simpa using hl 1 y x hy
  · intro g x hx
    change r 1 (MulAut.conj g x)
    simpa [MulAut.conj_apply] using hr _ _ g⁻¹ (hl 1 x g hx)
  · intro x hx
    by_cases h : r 1 x
    · exact Or.inl h
    · right
      have h' : r x 1 := by
        by_contra hn
        exact hx (ho.trichotomous 1 x h hn).symm
      change r 1 x⁻¹
      simpa using hl x 1 x⁻¹ h'

/-- Passing to the strict positive cone and reconstructing the order are inverse. -/
theorem orders_cones (G : Type*) [Group G] :
    ((orders G).Finite ↔ {P : Set G | Cone P}.Finite) ∧
    ((orders G).Nonempty ↔ {P : Set G | Cone P}.Nonempty) := by
  have h₁ : {P : Set G | Cone P} ⊆ positive '' orders G := by
    intro P hP
    refine ⟨relation P, cone_to_order hP, ?_⟩
    ext x
    simp [positive, relation]
  have h₂ : orders G ⊆ relation '' {P : Set G | Cone P} := by
    intro r hr
    refine ⟨positive r, cone_positive hr, ?_⟩
    funext x y
    apply propext
    change r 1 (x⁻¹ * y) ↔ r x y
    constructor
    · intro h
      simpa using hr.2.1 _ _ x h
    · intro h
      simpa using hr.2.1 _ _ x⁻¹ h
  refine ⟨⟨fun h => (h.image positive).subset h₁, fun h => (h.image relation).subset h₂⟩,
    ?_, ?_⟩
  · rintro ⟨r, hr⟩
    exact ⟨positive r, cone_positive hr⟩
  · rintro ⟨P, hP⟩
    exact ⟨relation P, cone_to_order hP⟩

end K225

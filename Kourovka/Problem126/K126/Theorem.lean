import K126.Assemble
import K126.Detector
import K126.Evaluate
import K126.Finish

/-! A negative answer to G. Busetto's Kourovka Notebook question 12.6. -/
set_option autoImplicit false
open scoped Pointwise
namespace K126

/-- The elementary construction uses the prime seven. -/
theorem busetto_negative :
  ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (H : Subgroup G),
    IsPGroup 7 H ∧ H.normalCore = ⊥ ∧
    (∀ X : Subgroup G, (H : Set G) * (X : Set G) = (X : Set G) * (H : Set G)) ∧
    ¬ IsPGroup 7 (G ⧸ Subgroup.centralizer (Subgroup.normalClosure (H : Set G) : Set G)) := by
  obtain ⟨G, inst, π, s, hs, hp, hr⟩ := firstLift
  let r : Rigid π s := ⟨hs, hp, hr⟩
  obtain ⟨d⟩ := detector π (fun w hw => by rw [map_pow, (hp w hw).1])
  obtain ⟨φ, hm, hv⟩ := d.assemble (weight π s) (evaluate d r)
  obtain ⟨c⟩ := getCharge φ hm hv
  exact ofCharge c

end K126

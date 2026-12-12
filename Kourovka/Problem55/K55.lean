import K55.Obstruction
import K55.UsePlaces
import K55.ResidueLaurent

/-! A negative answer to B. A. F. Wehrfritz's problem 5.5 in the Kourovka Notebook. -/
set_option autoImplicit false
namespace K55

theorem laurent_step : OneStep := by
  intro K _ _ τ E R H t ht ha hgen hB
  have := H.noetherian
  obtain ⟨P⟩ := Residue.places (α := τ false) (β := τ true)
    (σ := lower H false) (τ := lower H true) (R := R) (E := E)
    (fun _ hx => H.inc hx) H.fractions ht hgen
    (fun _ => rfl) (fun _ => rfl) (fun a => (hB.comm a).symm) (ha false) (ha true)
  exact use_places H t ht ha hgen P hB

theorem wehrfritz : Question := counterexample_of_step laurent_step

end K55


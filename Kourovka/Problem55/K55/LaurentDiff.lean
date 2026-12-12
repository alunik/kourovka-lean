import Mathlib

namespace K55.Laurent

/-- All iterated multiplicative differences of the given depth land in `base`. -/
def diff {U ι : Type*} [CommGroup U] (ρ : ι → MulAut U) (base : U → Prop) :
    ℕ → U → Prop
  | 0 => base
  | d+1 => fun u => ∀ i, diff ρ base d (ρ i u / u)

theorem diff_map {U V ι κ : Type*} [CommGroup U] [CommGroup V]
    {ρ : ι → MulAut U} {σ : κ → MulAut V} {B : U → Prop} {C : V → Prop}
    (f : U →* V) (j : κ → ι) (he : ∀ i u, f (ρ (j i) u) = σ i (f u))
    (hb : ∀ u, B u → C (f u)) {d : ℕ} {u : U} (h : diff ρ B d u) :
    diff σ C d (f u) := by
  induction d generalizing u with
  | zero => exact hb u h
  | succ d ih =>
    intro i
    simpa only [map_div, he] using ih (h (j i))

end K55.Laurent

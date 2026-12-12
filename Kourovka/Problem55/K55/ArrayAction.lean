import K55.Example
import K55.Balance

/-! Transferring the equation through finite index, with the central
coordinate removed only after applying the weight. -/
set_option autoImplicit false
namespace K55.Grid

def sectionH (p : ℤ × ℤ) : H := ⟨p.1,p.2,0⟩

/-- An additive weight with an explicitly recorded active set.
The value on the complement of the active set is ignored. -/
structure Observed (V : Type*) [AddCommGroup V] where
  nonzero : V → Prop
  val : V → ℚ
  add : ∀ a b, ThreeTerms (nonzero (a+b)) (nonzero a) (nonzero b)
    (val (a+b)) (val a) (val b)

variable {V : Type*} [AddCommGroup V]

/-- This form uses the orders of all words in the finite-index group,
as obtained from a simultaneous slope. -/
structure Shift (μ : Observed V) (w : H → V) (m : ℤ) (v : Plane) : Prop where
  survives : ∃ h, μ.nonzero (w h)
  center : ∀ h k : H, H.exps h = H.exps k →
    (μ.nonzero (w h) ↔ μ.nonzero (w k)) ∧ μ.val (w h) = μ.val (w k)
  change : ∀ h k : H, ∀ s t : ℤ, k.x = h.x + m*s → k.y = h.y + m*t →
    μ.nonzero (w h) → μ.val (w k) = μ.val (w h) + pair v (s,t)

def observed_array {μ : Observed V} {w : H → V} {m : ℤ} {v : Plane}
    (s : Shift μ w m v) (n : ℕ)
    (h : ∀ a : H, w a = w (a * (H.τ^n) H.X) + w (a * (H.τ^n) H.Y)) :
    Array m v (Xcol n) (Ycol n) where
  active p := μ.nonzero (w (sectionH p))
  weight p := μ.val (w (sectionH p))
  nonzero := by
    obtain ⟨a,ha⟩ := s.survives
    exact ⟨a.exps, (s.center a (sectionH a.exps) rfl).1.mp ha⟩
  translates i j a b := s.change _ _ a b rfl rfl
  triangle := by
    intro p
    have hx : H.exps (sectionH p * (H.τ^n) H.X) = H.exps (sectionH (p + Xcol n)) := by
      change p + H.exps ((H.τ^n) H.X) = p + Xcol n
      rw [H.exps_τ_pow]
      rfl
    have hy : H.exps (sectionH p * (H.τ^n) H.Y) = H.exps (sectionH (p + Ycol n)) := by
      change p + H.exps ((H.τ^n) H.Y) = p + Ycol n
      rw [H.exps_τ_pow]
      rfl
    have x := s.center _ _ hx
    have y := s.center _ _ hy
    have e := μ.add (w (sectionH p * (H.τ^n) H.X)) (w (sectionH p * (H.τ^n) H.Y))
    rw [← h (sectionH p), x.1, y.1, x.2, y.2] at e
    exact e

/-- The effective shifts necessarily vanish for an infinite subfamily.
Each completed summand may use its own vector space. -/
theorem simultaneous_obstruction {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Bool × ι → Type*} [∀ i, AddCommGroup (E i)] {m : ℤ} (hm : 0 < m)
    (b : Bool × ι → Plane) (hdet : ∑ i, b i = (0 : Plane))
    (S : Set ℕ) (hs : S.Infinite) (θ : ℕ → Plane)
    (μ : ∀ i, Observed (E i)) (w : ℕ → ∀ i, H → E i)
    (shift : ∀ n ∈ S, ∀ i, Shift (μ i) (w n i) m (b i + signed (place i) (θ n)))
    (equation : ∀ n ∈ S, ∀ i a,
      w n i a = w n i (a * (H.τ^n) H.X) + w n i (a * (H.τ^n) H.Y)) :
    ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧ ∃ n₀ ∈ T, ∀ n ∈ T,
      θ n = θ n₀ ∧ ∀ i, b i + signed (place i) (θ n) = 0 :=
  common_twist hm b hdet S hs θ (fun n hn i =>
    ⟨observed_array (shift n hn i) n (equation n hn i)⟩)

end K55.Grid

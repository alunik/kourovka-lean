import K55.Grid

/-! The two places force all effective slopes to vanish. The determinant
hypothesis is a sum across both lists, including repetitions by dimension.
The shift is universally quantified inside the eventual statement. -/

set_option autoImplicit false
open Filter
namespace K55.Grid

def step (h : ℤ × ℤ) : ℤ × ℤ := (2*h.1 + h.2,h.1 + h.2)

def Xcol (n : ℕ) := step^[n] (1,0)
def Ycol (n : ℕ) := step^[n] (0,1)

theorem ray_of_array {m : ℤ} (hm : 0 < m) {v : Plane} {n : ℕ}
    (A : Array m v (Xcol n) (Ycol n)) : OnFan (rotate n v) := by
  have h := array_fan hm A
  unfold Xcol Ycol step at h
  rw [rotating_pair, rotating_pair] at h
  simpa only [pair,Int.cast_one,Int.cast_zero,mul_one,mul_zero,add_zero,zero_add,
    Prod.mk.eta] using h

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def place : Bool × ι → Bool := Prod.fst

omit [Nonempty ι] in
private lemma both_places_cancel (b : Bool × ι → Plane)
    (h : ∑ i, b i = (0 : Plane)) (θ : Plane) :
    ∑ i, (b i + signed (place i) θ) = (0 : Plane) := by
  rw [Finset.sum_add_distrib, h, zero_add]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [place,signed]

/-- The same set of exceptional n works for every Laurent monomial twist. -/
theorem balanced_arrays {m : ℤ} (hm : 0 < m) (b : Bool × ι → Plane)
    (hdet : ∑ i, b i = (0 : Plane)) :
    ∀ᶠ n : ℕ in cofinite, ∀ θ : Plane,
      (∀ i, Nonempty (Array m (b i + signed (place i) θ) (Xcol n) (Ycol n))) →
      ∀ i, b i + signed (place i) θ = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := fan_balance b place ⟨(true,i), rfl⟩ ⟨(false,i), rfl⟩
  filter_upwards [h] with n hn θ harr
  apply hn θ
  · intro j
    obtain ⟨A⟩ := harr j
    exact ray_of_array hm A
  · rw [← map_sum, both_places_cancel b hdet, map_zero]

theorem common_twist {m : ℤ} (hm : 0 < m) (b : Bool × ι → Plane)
    (hdet : ∑ i, b i = (0 : Plane)) (S : Set ℕ) (hs : S.Infinite) (θ : ℕ → Plane)
    (harr : ∀ n ∈ S, ∀ i, Nonempty (Array m (b i + signed (place i) (θ n))
      (Xcol n) (Ycol n))) :
    ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧ ∃ n₀ ∈ T, ∀ n ∈ T,
      θ n = θ n₀ ∧ ∀ i, b i + signed (place i) (θ n) = 0 := by
  classical
  let E := {n | ∀ t : Plane,
    (∀ i, Nonempty (Array m (b i + signed (place i) t) (Xcol n) (Ycol n))) →
    ∀ i, b i + signed (place i) t = 0}
  have hc : Eᶜ.Finite := balanced_arrays hm b hdet
  have hi : (S \ Eᶜ).Infinite := hs.sdiff hc
  have clear (n : ℕ) (hn : n ∈ S \ Eᶜ) :
      ∀ i, b i + signed (place i) (θ n) = 0 := by
    have he : n ∈ E := not_not.mp hn.2
    exact he (θ n) (harr n hn.1)
  obtain ⟨n₀,h₀⟩ := hi.nonempty
  refine ⟨_, Set.sdiff_subset, hi, n₀,h₀, ?_⟩
  intro n hn
  refine ⟨?_,clear n hn⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := (clear n hn (true,i)).trans (clear n₀ h₀ (true,i)).symm
  exact add_left_cancel (by simpa [signed,place] using h :
    b (true,i) + θ n = b (true,i) + θ n₀)

end K55.Grid

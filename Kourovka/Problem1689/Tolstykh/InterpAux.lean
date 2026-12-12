import Tolstykh.Core

set_option autoImplicit false
noncomputable section
open FreeGroup (of)
open Function

namespace Tolstykh.Interp
universe u
variable {X : Type u}
section
variable [Infinite X]

/-- Transport the action to the renamed generators and fix all omitted letters. -/
private def onImage (e : X ↪ X) (f : AutF X) : FreeGroup X →* FreeGroup X := by
  classical
  exact FreeGroup.lift (fun x =>
    if x ∈ Set.range e then FreeGroup.map e (f (of (invFun e x))) else of x)

private theorem onImage_out (e : X ↪ X) (f : AutF X) {x : X} (h : x ∉ Set.range e) :
    onImage e f (of x) = of x := by
  simp [onImage, h]

private theorem onImage_in (e : X ↪ X) (f : AutF X) (x : X) :
    onImage e f (of (e x)) = FreeGroup.map e (f (of x)) := by
  have hx : e x ∈ Set.range e := ⟨x, rfl⟩
  simp [onImage, hx, leftInverse_invFun e.injective x]

private theorem onImage_map (e : X ↪ X) (f : AutF X) (w : FreeGroup X) :
    onImage e f (FreeGroup.map e w) = FreeGroup.map e (f w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of x => simp [onImage_in]
  | inv_of x => simp [onImage_in]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]

private theorem onImage_left (e : X ↪ X) (f : AutF X) :
    LeftInverse (onImage e (f⁻¹)) (onImage e f) := by
  intro w
  have aux (x : X) : onImage e f⁻¹ (onImage e f (of x)) = of x := by
    by_cases h : x ∈ Set.range e
    · obtain ⟨x, rfl⟩ := h
      rw [onImage_in, onImage_map]
      simp
    · rw [onImage_out _ _ h, onImage_out _ _ h]
  induction w using FreeGroup.induction_on with
  | one => simp
  | of x => exact aux x
  | inv_of x => rw [map_inv, map_inv, aux]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

def compress (e : X ↪ X) (f : AutF X) : AutF X where
  toFun := onImage e f
  invFun := onImage e f⁻¹
  left_inv := onImage_left e f
  right_inv := by intro x; simpa using onImage_left e f⁻¹ x
  map_mul' := (onImage e f).map_mul

theorem compress_fixed (e : X ↪ X) (f : AutF X) {x : X} (h : x ∉ Set.range e) :
    compress e f (of x) = of x := onImage_out e f h

theorem compress_agrees (e : X ↪ X) (f : AutF X) {x : X} (hx : e x = x)
    (hf : ∀ y ∈ foot (f (of x)), e y = y) : compress e f (of x) = f (of x) := by
  change onImage e f (of x) = f (of x)
  have h := onImage_in e f x
  rw [hx] at h
  rw [h]
  exact foot_eq _ (FreeGroup.map e) (MonoidHom.id _) (fun y hy => by simp [hf y hy])

end

/-- Eventual agreement on generators determines a limiting homomorphism. -/
private theorem hom_limit (a : ℕ → AutF X)
    (h : ∀ x, ∃ w, ∃ N : ℕ, ∀ n ≥ N, a n (of x) = w) :
    ∃ f : FreeGroup X →* FreeGroup X, ∀ w, ∃ N : ℕ, ∀ n ≥ N, a n w = f w := by
  let u := fun x => (h x).choose
  have hu (x : X) : ∃ N : ℕ, ∀ n ≥ N, a n (of x) = u x := (h x).choose_spec
  refine ⟨FreeGroup.lift u, ?_⟩
  intro w
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, fun n _ => by simp⟩
  | of x => simpa using hu x
  | inv_of x hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, fun n hn => by rw [map_inv, map_inv, hN n hn]⟩
  | mul a b ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    refine ⟨max N M, fun n hn => ?_⟩
    rw [map_mul, hN n ((le_max_left _ _).trans hn), hM n ((le_max_right _ _).trans hn), map_mul]

/-- Eventual inverse values ensure that the limiting map is an automorphism. -/
theorem aut_limit (a : ℕ → AutF X)
    (h : ∀ x, ∃ w, ∃ N : ℕ, ∀ n ≥ N, a n (of x) = w)
    (k : ∀ x, ∃ w, ∃ N : ℕ, ∀ n ≥ N, (a n)⁻¹ (of x) = w) :
    ∃ f : AutF X, ∀ w, ∃ N : ℕ, ∀ n ≥ N, a n w = f w := by
  obtain ⟨f, hf⟩ := hom_limit a h
  obtain ⟨g, hg⟩ := hom_limit (fun n => (a n)⁻¹) k
  have hgf : LeftInverse g f := by
    intro w
    obtain ⟨N, hN⟩ := hf w
    obtain ⟨M, hM⟩ := hg (f w)
    rw [← hM (max N M) (le_max_right N M), ← hN (max N M) (le_max_left N M)]
    simp
  have hfg : RightInverse g f := by
    intro w
    obtain ⟨N, hN⟩ := hg w
    obtain ⟨M, hM⟩ := hf (g w)
    rw [← hM (max N M) (le_max_right N M), ← hN (max N M) (le_max_left N M)]
    simp
  exact ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, map_mul' := f.map_mul }, hf⟩

end Tolstykh.Interp

import K1352.Rules
namespace K1352.Forest
noncomputable section
open Classical
variable {I X Y V : Type} {T : I → Theory} (F : Forest T X) {j : I}

theorem assign (B : Model (T j) Y) (d : X → Y)
    (e : V → X) (he : Function.Injective e) (r : V → ℕ) (b : Y)
    (q : V → (V → Y) → Y)
    (hq : ∀ v, F.root (e v) ≠ some j → ∀ a a', (∀ w, r w < r v → a w = a' w) → q v a = q v a')
    (hk : ∀ v, F.root (e v) = some j → ∀ w, e w ∈ F.kids (e v) → r w < r v) :
    ∃ f : X → Y, Pres (F.m j) B f ∧
      (∀ x, F.root x ≠ some j → (∀ v, e v ≠ x) → f x = d x) ∧
      ∀ v, F.root (e v) ≠ some j → f (e v) = q v (f ∘ e) := by
  let ext (a : V → Y) (x : X) := if h : ∃ v, e v = x then a h.choose else d x
  have atE (a : V → Y) (v : V) : ext a (e v) = a v := by
    unfold ext
    rw [dite_eq_left (show ∃ w, e w = e v from ⟨v,rfl⟩)]
    congr 1
    exact he (Exists.choose_spec (show ∃ w, e w = e v from ⟨v,rfl⟩))
  let p (v : V) (a : V → Y) :=
    if F.root (e v) = some j then F.lift j B (ext a) (e v) else q v a
  have hp : ∀ v a a', (∀ w, r w < r v → a w = a' w) → p v a = p v a' := by
    intro v a a' h
    unfold p
    split
    · rename_i hv
      apply F.det hv (F.lift_pres j B (ext a)) (F.lift_pres j B (ext a'))
      intro z hz
      rw [F.lift_at _ _ _ (F.alien hv hz), F.lift_at _ _ _ (F.alien hv hz)]
      by_cases hh : ∃ w, e w = z
      · obtain ⟨w,rfl⟩ := hh
        rw [atE, atE, h w (hk _ hv w hz)]
      · simp [ext, hh]
    · exact hq v (by assumption) _ _ h
  obtain ⟨a,ha⟩ := triangular b r p hp
  let f := F.lift j B (ext a)
  have fe (v : V) : f (e v) = a v := by
    by_cases h : F.root (e v) = some j
    · exact (show f (e v) = p v a by simp [p,h,f]).trans (ha v).symm
    · exact (F.lift_at _ _ _ h).trans (atE a v)
  refine ⟨f, F.lift_pres j B _, ?_, ?_⟩
  · intro x hx h
    exact (F.lift_at j B (ext a) hx).trans (dite_eq_right (not_exists.mpr h))
  · intro v hv
    have eqa : f ∘ e = a := funext fe
    rw [eqa, fe]
    exact (ha v).trans (ite_eq_right hv)
end
end K1352.Forest

import K2047.GluePatch

open Set

namespace K2047.Glue

private def block (b c : Bool) : Set X :=
  Sum.inr '' ({x : Bits | x 0 = c} ∩ {x : Bits | x 1 = b})

private def prepend (c : Bool) : X → X := Sum.elim Sum.inl (Sum.inr ∘ prep c)

private lemma bitClopen (n : ℕ) (b : Bool) : IsClopen {x : Bits | x n = b} :=
  (isClopen_discrete {b}).preimage (continuous_apply n)

private lemma rightClopen {s : Set Bits} (hs : IsClopen s) :
    IsClopen ((Sum.inr : Bits → X) '' s) :=
  ⟨isClosedMap_inr _ hs.isClosed, isOpenMap_inr _ hs.isOpen⟩

/-- Prepending a bit takes the one-bit cylinder bijectively onto the
two-bit cylinder. Dropping the first bit recovers its input. -/
private lemma prependPatch (b c : Bool) : Patch (C b) (block b c) (prepend c) := by
  have hc : Continuous (prep c) := by
    apply continuous_pi
    rintro (_ | n)
    · exact continuous_const
    · exact continuous_apply n
  refine ⟨rightClopen (bitClopen 0 b),
    rightClopen ((bitClopen 0 c).inter (bitClopen 1 b)),
    (continuous_inl.sumElim (continuous_inr.comp hc)).continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨prep c x, ⟨rfl, hx⟩, rfl⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ he
    have e : prep c x = prep c y := Sum.inr.inj he
    have hxy : x = y := funext fun n => congrFun e (n + 1)
    exact congrArg Sum.inr hxy
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    let y : Bits := fun n => x (n + 1)
    refine ⟨.inr y, ⟨y, hx', rfl⟩, ?_⟩
    have e : prep c y = x := by
      funext n
      cases n with
      | zero => exact (show x 0 = c from hx).symm
      | succ => rfl
    exact congrArg Sum.inr e

private lemma otherBit (b : Bool) : (B \ C b).Nonempty := by
  let z : Bits := fun _ => !b
  refine ⟨.inr z, ⟨z, rfl⟩, ?_⟩
  rintro ⟨x, hx, he⟩
  have h : x = z := Sum.inr.inj he
  subst x
  exact (Bool.not_eq_self b).mp hx

/-- Complete the prefix prescription on the complementary clopen pieces of B. -/
theorem makePrefix (iso : ∀ s t : Set X, IsClopen s → s.Nonempty →
    IsClopen t → t.Nonempty → Nonempty (s ≃ₜ t)) (b c : Bool) :
    ∃ f : X → X, ContinuousOn f B ∧ BijOn f B B ∧
      ∀ x : Bits, x 0 = b → f (.inr x) = .inr (prep c x) := by
  have hsub : block b c ⊆ C c := image_mono inter_subset_left
  have nt : (B \ block b c).Nonempty := by
    obtain ⟨x, hx, hn⟩ := otherBit c
    exact ⟨x, hx, fun hm => hn (hsub hm)⟩
  obtain ⟨f, p, hf⟩ := (prependPatch b c).fill iso
    (show IsClopen B from isClopen_range_inr) (image_subset_range _ _)
    (image_subset_range _ _) (otherBit b) nt
  exact ⟨f, p.cont, p.bij, fun x hx => hf (show Sum.inr x ∈ C b from ⟨x, hx, rfl⟩)⟩

end K2047.Glue

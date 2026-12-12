import Neumann.RowBasic

/-! Positive sets admit copies of the row respecting all earlier levels. -/

namespace Neumann

open Function Set

private theorem injection_into {X : Set ℕ} (hx : X.Infinite) :
    ∃ f : ℕ → ℕ, Injective f ∧ ∀ a, f a ∈ X := by
  let e : ℕ ↪ X := hx.natEmbedding X
  exact ⟨fun a => (e a).val, Subtype.val_injective.comp e.injective, fun a => (e a).property⟩

private def liftRows (s : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.pair (s n.unpair.1) (f n.unpair.1 n.unpair.2)

private theorem liftRows_pair (s : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (a b : ℕ) :
    liftRows s f (Nat.pair a b) = Nat.pair (s a) (f a b) := by
  simp [liftRows]

private theorem liftRows_inj {s : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hs : Injective s) (hf : ∀ a, Injective (f a)) : Injective (liftRows s f) := by
  intro x y h
  obtain ⟨a, b, rfl⟩ : ∃ a b, Nat.pair a b = x := ⟨_, _, Nat.pair_unpair x⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d, Nat.pair c d = y := ⟨_, _, Nat.pair_unpair y⟩
  rw [liftRows_pair, liftRows_pair, Nat.pair_eq_pair] at h
  have hac := hs h.1
  subst c
  exact congrArg _ (hf a h.2)

private theorem slice_liftRows {s : ℕ → ℕ} (hs : Injective s) (f : ℕ → ℕ → ℕ)
    (S : Set ℕ) (a : ℕ) :
    slice (liftRows s f '' S) (s a) = f a '' slice S a := by
  ext b
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d, Nat.pair c d = x := ⟨_, _, Nat.pair_unpair x⟩
    rw [liftRows_pair, Nat.pair_eq_pair] at he
    have hc := hs he.1
    subst c
    exact ⟨d, hx, he.2⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨Nat.pair a c, hc, liftRows_pair s f a c⟩

private theorem small_liftRows {s : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {j : ℕ}
    (hs : Injective s) (hf : ∀ a (T : Set ℕ), small j (f a '' T) ↔ small j T)
    (S : Set ℕ) : small (j+1) (liftRows s f '' S) ↔ small (j+1) S := by
  have eq : {a | ¬ small j (slice (liftRows s f '' S) a)} =
      s '' {a | ¬ small j (slice S a)} := by
    ext a
    constructor
    · intro ha
      change ¬ small j (slice (liftRows s f '' S) a) at ha
      have hne : (slice (liftRows s f '' S) a).Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty.mp hn] at ha
        exact ha (small_empty j)
      obtain ⟨b, x, _, he⟩ := hne
      have he' := (Nat.pair_eq_pair.mp he).1
      subst a
      rw [slice_liftRows hs, hf] at ha
      exact ⟨x.unpair.1, ha, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      change ¬ small j (slice (liftRows s f '' S) (s c))
      rw [slice_liftRows hs, hf]
      exact hc
  rw [small_succ, small_succ, eq, Set.finite_image_iff hs.injOn]

/-- A positive set at level k contains an injective copy reflecting every level through k. -/
theorem row_copy {k : ℕ} {X : Set ℕ} (hx : ¬ small k X) :
    ∃ f : ℕ → ℕ, Injective f ∧ (∀ a, f a ∈ X) ∧
      ∀ j ≤ k, ∀ S : Set ℕ, small j (f '' S) ↔ small j S := by
  induction k generalizing X with
  | zero =>
    obtain ⟨f, hf, hX⟩ := injection_into (X := X) hx
    refine ⟨f, hf, hX, ?_⟩
    intro j hj S
    have h := Nat.eq_zero_of_le_zero hj
    subst j
    exact Set.finite_image_iff hf.injOn
  | succ k ih =>
    let T := {a | ¬ small k (slice X a)}
    obtain ⟨s, hs, hsX⟩ := injection_into (X := T) hx
    have hex (a : ℕ) := ih (X := slice X (s a)) (hsX a)
    let f (a : ℕ) := (hex a).choose
    have hf (a : ℕ) := (hex a).choose_spec
    have hi : Injective (liftRows s f) := liftRows_inj hs (fun a => (hf a).1)
    refine ⟨liftRows s f, hi, fun x => (hf x.unpair.1).2.1 x.unpair.2, ?_⟩
    intro j hj S
    cases j with
    | zero => exact Set.finite_image_iff hi.injOn
    | succ j =>
      exact small_liftRows hs (fun a => (hf a).2.2 j (Nat.le_of_succ_le_succ hj)) S

end Neumann

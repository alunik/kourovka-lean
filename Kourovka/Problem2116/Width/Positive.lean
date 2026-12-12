import Width.Tree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.Group.Action.End

noncomputable section
namespace Width

/-- Realize a cycle by left translation on a copy of the finite cyclic group inside F. -/
private theorem cycle_exists (n : ℕ) : ∃ h : H, orderOf h = n + 2 := by
  let A := Multiplicative (ZMod (n + 2))
  let e : A ↪ F := ⟨fun x => FreeGroup.of x.toAdd.val, fun _ _ he =>
    Multiplicative.toAdd.injective ((ZMod.val_injective _) (FreeGroup.of_injective he))⟩
  let f := MulAction.toPermHom A A
  have hf : Function.Injective f := by
    intro a b hab
    have h : a * 1 = b * 1 := congrArg (fun p : Equiv.Perm A => p 1) hab
    simpa using h
  refine ⟨Equiv.Perm.viaEmbeddingHom e (f (Multiplicative.ofAdd 1)), ?_⟩
  rw [orderOf_injective _ (Equiv.Perm.viaEmbeddingHom_injective e),
    orderOf_injective f hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

private def digitCycle (n : ℕ) : H := (cycle_exists n).choose

private theorem digitCycle_order (n : ℕ) : orderOf (digitCycle n) = n + 2 :=
  (cycle_exists n).choose_spec

private theorem digitCycle_ne_one (n : ℕ) : digitCycle n ≠ 1 := by
  intro h
  have h' := digitCycle_order n
  rw [h, orderOf_one] at h'
  omega

private def tick (n : ℕ) : G := move n (digitCycle n)

private def letters : Set G := {a | a ∈ B ∨ ∃ n, a = tick n}

private theorem tick_pow (n : ℕ) : (tick n) ^ (n + 1) = (tick n)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, tick, ← map_pow, ← digitCycle_order n, pow_orderOf_eq_one, map_one]

private theorem tick_high (r : ℕ) : ¬ Low r ((tick (r + 1)).val o) := by
  intro h
  have ht := h (r + 1) (Nat.lt_succ_self _)
  rw [tick, move_at] at ht
  change digitCycle (r + 1) * 1 = 1 at ht
  exact digitCycle_ne_one (r + 1) ((mul_one _).symm.trans ht)

private theorem generated
    (factor : ∀ (p g : G) (r : ℕ), Low r (g.val o) → ¬ Low r (p.val o) →
      ∃ b ∈ B, ∃ c ∈ B, g = p⁻¹ * b * p * c)
    (g : G) : ∃ n, Word letters g n := by
  obtain ⟨r, hr⟩ := (g.val o).property
  obtain ⟨b, hb, c, hc, hg⟩ := factor (tick (r + 1)) g r hr (tick_high r)
  let w := List.replicate (r + 2) (tick (r + 1)) ++ [b, tick (r + 1), c]
  refine ⟨w.length, w, ?_, ?_, le_rfl⟩
  · intro a ha
    have ht : tick (r + 1) ∈ letters := Or.inr ⟨_, rfl⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact (List.mem_replicate.mp ha).2.symm ▸ ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inl hb
      · exact ht
      · exact Or.inl hc
  · simp only [w, List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one]
    rw [tick_pow (r + 1), hg, mul_assoc, mul_assoc]

/-- A positive word evaluated on the origin either returns there or has a level
    above which all digits are trivial. At this level the digit records a
    positive number of translations bounded by the word length. -/
private def RecordAt (x : X) (d : ℕ) : Prop :=
  ∃ n k : ℕ, 0 < k ∧ k ≤ d ∧ Low n x ∧ x.1 n = digitCycle n ^ k

private theorem new_record (j : ℕ) (x : X) (d : ℕ)
    (hx : ∀ i, j ≤ i → x.1 i = 1) : RecordAt ((tick j).val x) (d + 1) := by
  refine ⟨j, 1, Nat.zero_lt_one, Nat.succ_pos d, ?_, ?_⟩
  · intro i hi
    exact (move_off _ _ _ _ hi.ne').trans (hx i hi.le)
  · rw [tick, move_at, hx j le_rfl, mul_one, pow_one]

private theorem step_tick (x : X) (d : ℕ) (j : ℕ)
    (hx : x = o ∨ RecordAt x d) : RecordAt ((tick j).val x) (d + 1) := by
  rcases hx with rfl | ⟨n, k, hk, hd, hn, he⟩
  · exact new_record j o d (fun _ _ => rfl)
  rcases lt_trichotomy j n with hj | hj | hj
  · refine ⟨n, k, hk, hd.trans (Nat.le_succ _), ?_, ?_⟩
    · intro i hi
      exact (move_off _ _ _ _ (hj.trans hi).ne').trans (hn i hi)
    · exact (move_off _ _ _ _ hj.ne').trans he
  · subst n
    refine ⟨j, k + 1, Nat.succ_pos k, Nat.succ_le_succ hd, ?_, ?_⟩
    · intro i hi
      exact (move_off _ _ _ _ hi.ne').trans (hn i hi)
    · rw [tick, move_at, he, pow_succ']
  · exact new_record j x d (fun i hi => hn i (hj.trans_le hi))

private theorem positive_record (w : List G) (hw : ∀ a ∈ w, a ∈ letters) :
    w.prod.val o = o ∨ RecordAt (w.prod.val o) w.length := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    change a.val (w.prod.val o) = o ∨ RecordAt (a.val (w.prod.val o)) (w.length + 1)
    rcases hw a List.mem_cons_self with ha | ⟨j, rfl⟩
    · have ho : a.val o = o := ha
      rcases ht with ht | ⟨n, k, hk, hd, hn, he⟩
      · exact Or.inl ((congrArg a.val ht).trans ho)
      · have hlo : Low n (a.val o) := by rw [ho]; exact fun _ _ => rfl
        exact Or.inr ⟨n, k, hk, hd.trans (Nat.le_succ _),
          (low_iff a n hlo _).mpr hn, (fixed_digit a ha n _ hn).trans he⟩
    · exact Or.inr (step_tick _ _ j ht)

private theorem inverse_long (m : ℕ) : ¬ Word letters (move m (digitCycle m)⁻¹) m := by
  rintro ⟨w, hw, he, hlen⟩
  have hr := positive_record w hw
  rw [he] at hr
  have hd : ((move m (digitCycle m)⁻¹).val o).1 m = (digitCycle m)⁻¹ :=
    (move_at _ _ _).trans (mul_one _)
  have hne : (digitCycle m)⁻¹ ≠ 1 := inv_ne_one.mpr (digitCycle_ne_one _)
  rcases hr with h | ⟨n, k, hk, hwk, hn, hpow⟩
  · rw [h] at hd
    exact hne hd.symm
  rcases lt_trichotomy n m with h | h | h
  · exact hne (hd.symm.trans (hn _ h))
  · subst m
    have h1 : digitCycle n ^ (k + 1) = 1 := by
      rw [pow_succ, ← hpow, hd, inv_mul_cancel]
    have hdiv := orderOf_dvd_of_pow_eq_one h1
    rw [digitCycle_order] at hdiv
    have := Nat.le_of_dvd (Nat.succ_pos k) hdiv
    omega
  · have h1 : digitCycle n ^ k = 1 :=
      hpow.symm.trans (move_off _ _ _ _ h.ne')
    have hdiv := orderOf_dvd_of_pow_eq_one h1
    rw [digitCycle_order] at hdiv
    have := Nat.le_of_dvd hk hdiv
    omega

theorem positive
    (factor : ∀ (p g : G) (r : ℕ), Low r (g.val o) → ¬ Low r (p.val o) →
      ∃ b ∈ B, ∃ c ∈ B, g = p⁻¹ * b * p * c) :
    ∃ S : Set G, (∀ g, ∃ n, Word S g n) ∧ ∀ n, ∃ g, ¬ Word S g n :=
  ⟨letters, generated factor, fun n => ⟨_, inverse_long n⟩⟩

end Width

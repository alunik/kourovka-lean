import K2179.Wandering

/-! Whole request cylinders for the bounded signed powers. -/
namespace K2179.Wandering
open K2179.Insert

theorem shift_patches : Patches binaryShift := by
  intro b p
  obtain ⟨i, y, he⟩ := chart_cover b (put p (fun _ => false))
  exact patch_via (f := binaryShift) (g := blank) (b := b) (c := b) he
    (shift_chart b i) (fun r _ => blank_patches b r)

theorem iterate_patches {g : Pair} (hp : Patches g) (n : ℕ) : Patches (power g n) := by
  induction n with
  | zero => exact blank_patches
  | succ n ih =>
    intro b p
    obtain ⟨a, u, hu⟩ := ih b p
    obtain ⟨d, v, hv⟩ := hp b u
    refine ⟨a ++ d, v, fun x => ?_⟩
    change (g b)^[n+1] _ = _
    rw [Function.iterate_succ_apply', ← List.append_assoc, put_append]
    change g b (power g n b _) = _
    rw [hu, ← put_append, hv]

theorem move_blank (m : ℕ) : move m blank = binaryShift := by
  have e (b : Bool) (x : X) : pack (box m) (fun _ => blank) b x = x := by
    by_cases h : Hit (box m) x
    · obtain ⟨i, y, rfl⟩ := h
      exact pack_in (separate m) (fun _ => blank) b i y
    · exact pack_out h _ _
  funext b x
  cases b <;> simp only [move, compose, e]

def crossing (j m n : ℕ) : Prop := j ≤ m ∧ m < j+n

instance (j m n : ℕ) : Decidable (crossing j m n) := by unfold crossing; infer_instance

theorem pass_right (j m n : ℕ) (x : X) (f : Pair) :
    power (move m f) n false (put (addresses j) x) =
      put (addresses (j+n)) (if crossing j m n then f false x else x) := by
  induction n with
  | zero =>
    have h : ¬crossing j m 0 := by unfold crossing; omega
    rw [ite_eq_right h]; rfl
  | succ n ih =>
    change ((move m f) false)^[n+1] _ = _
    rw [Function.iterate_succ_apply']
    change binaryShift false (pack (box m) (fun _ => f) false
        (power (move m f) n false _)) = _
    rw [ih]
    by_cases h : j+n = m
    · have ha : ¬crossing j m n := by unfold crossing; omega
      have hb : crossing j m (n+1) := by unfold crossing; omega
      rw [ite_eq_right ha, ite_eq_left hb, Nat.add_succ, h]
      change binaryShift false (pack (box m) (fun _ => f) false (put (box m ()) x)) = _
      rw [pack_in (separate m)]
      exact right m _
    · have hw : crossing j m (n+1) = crossing j m n := by
        apply propext
        unfold crossing
        omega
      rw [pack_out (outside h _), right, ← Nat.add_assoc j n 1]
      simp only [hw]

theorem pass_left (j m n : ℕ) (x : X) (f : Pair) :
    power (move m f) n true (put (addresses (j+n)) x) =
      put (addresses j) (if crossing j m n then f true x else x) := by
  induction n generalizing x with
  | zero =>
    have h : ¬crossing j m 0 := by unfold crossing; omega
    rw [ite_eq_right h]; rfl
  | succ n ih =>
    change ((move m f) true)^[n+1] _ = _
    rw [Function.iterate_succ_apply, Nat.add_succ]
    change power (move m f) n true
      (pack (box m) (fun _ => f) true (binaryShift true (put (addresses (j+n+1)) x))) = _
    rw [left]
    by_cases h : j+n = m
    · have ha : ¬crossing j m n := by unfold crossing; omega
      have hb : crossing j m (n+1) := by unfold crossing; omega
      have he : ∀ y, pack (box m) (fun _ => f) true (put (addresses (j+n)) y) =
          put (addresses (j+n)) (f true y) := by
        intro y
        rw [h]
        exact pack_in (separate m) (fun _ => f) true () y
      rw [he, ih, ite_eq_right ha, ite_eq_left hb]
    · have hw : crossing j m (n+1) = crossing j m n := by
        apply propext
        unfold crossing
        omega
      rw [pack_out (outside h _), ih]
      simp only [hw]

theorem power_family {n m : ℕ} (hn : n ≤ m) : Family (fun f => power (move m f) n) := by
  refine ⟨(bounded_power hn).valid, ?_, ?_⟩
  · intro b x
    have h := power_valid (move_valid m blank_valid) n
    cases b
    · rcases forward m n x with hx | ⟨j, z, hj, hmax, hz⟩
      · exact Or.inl hx
      let k := j - n
      have ek : k+n = j := by unfold k; omega
      have ck : crossing k m n := by unfold crossing k; omega
      have hit (f : Pair) (y : X) : power (move m f) n false (put (addresses k) y) =
          put (addresses j) (f false y) := by rw [pass_right, ite_eq_left ck, ek]
      refine Or.inr ⟨false, addresses k, addresses j, z, ?_, hit⟩
      apply (Function.LeftInverse.injective (h.undo false))
      rw [hz, hit]
    · rcases backward m n hn x with hx | ⟨j, z, hj, hmin, hz⟩
      · exact Or.inl hx
      have ck : crossing j m n := ⟨hj, hmin⟩
      have hit (f : Pair) (y : X) : power (move m f) n true (put (addresses (j+n)) y) =
          put (addresses j) (f true y) := by rw [pass_left, ite_eq_left ck]
      refine Or.inr ⟨true, addresses (j+n), addresses j, z, ?_, hit⟩
      apply (Function.LeftInverse.injective (h.undo true))
      rw [hz, hit]
  · rw [move_blank]
    exact iterate_patches shift_patches n

theorem signed_family (m : ℕ) (n : ℤ) (hn : n.natAbs ≤ m) :
    Family (fun f => flip (decide (n < 0)) (power (move m f) n.natAbs)) := by
  have h := power_family hn
  exact ⟨fun f hf => (h.valid f hf).flip _, fun b x => h.calls _ x, fun b => h.patches _⟩

#print axioms signed_family
end K2179.Wandering

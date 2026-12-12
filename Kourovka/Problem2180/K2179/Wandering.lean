import K2179.Insertion

/-! A single binary shift works at every finite bound M. Put the free map
in the M-th shift box. During the next M forward or backward steps, after
a point reads that map once it moves through boxes that cannot read it again. -/

namespace K2179.Wandering
open K2179.Insert

def box (m : ℕ) (_ : Unit) := addresses m

theorem separate (m : ℕ) : Sep (box m) := fun _ _ _ _ _ => Subsingleton.elim ..

noncomputable def move (m : ℕ) (f : Pair) : Pair :=
  compose binaryShift (pack (box m) (fun _ => f))

theorem move_valid (m : ℕ) {f : Pair} (hf : Valid f) : Valid (move m f) :=
  binaryShift_valid.compose (pack_valid (separate m) (fun _ => hf))

def power (g : Pair) (n : ℕ) : Pair := fun b => (g b)^[n]

theorem power_valid {g : Pair} (hg : Valid g) (n : ℕ) : Valid (power g n) := by
  induction n with
  | zero => exact blank_valid
  | succ n ih =>
    have e : power g (n+1) = compose g (power g n) := by
      funext b x
      cases b
      · exact Function.iterate_succ_apply' _ _ _
      · exact Function.iterate_succ_apply _ _ _
    rw [e]
    exact hg.compose ih

theorem right (n : ℕ) (x : X) :
    binaryShift false (put (addresses n) x) = put (addresses (n+1)) x := S_step n x

theorem left (n : ℕ) (x : X) :
    binaryShift true (put (addresses (n+1)) x) = put (addresses n) x := by
  rw [← right]
  exact binaryShift_valid.undo false _

theorem outside {j m : ℕ} (e : j ≠ m) (x : X) :
    ¬ Hit (box m) (put (addresses j) x) := by
  rintro ⟨_, y, hy⟩
  exact e (addresses_sep j m x y hy)

theorem forward (m n : ℕ) (x : X) :
    (∃ y, ∀ f, power (move m f) n false x = y) ∨
      ∃ j z, m < j ∧ j ≤ m+n ∧
        ∀ f, power (move m f) n false x = put (addresses j) (f false z) := by
  induction n with
  | zero => exact Or.inl ⟨x, fun _ => rfl⟩
  | succ n ih =>
    have step (f : Pair) : power (move m f) (n+1) false x =
        binaryShift false (pack (box m) (fun _ => f) false (power (move m f) n false x)) :=
      Function.iterate_succ_apply' _ _ _
    rcases ih with ⟨y, hy⟩ | ⟨j, z, hj, hmax, hz⟩
    · by_cases h : Hit (box m) y
      · obtain ⟨u, z, rfl⟩ := h
        refine Or.inr ⟨m+1, z, by omega, by omega, fun f => ?_⟩
        rw [step, hy, pack_in (separate m)]
        exact right _ _
      · exact Or.inl ⟨binaryShift false y, fun f => by rw [step, hy, pack_out h]⟩
    · refine Or.inr ⟨j+1, z, by omega, by omega, fun f => ?_⟩
      rw [step, hz, pack_out (outside hj.ne' _), right]

theorem backward (m n : ℕ) (hn : n ≤ m) (x : X) :
    (∃ y, ∀ f, power (move m f) n true x = y) ∨
      ∃ j z, j ≤ m ∧ m < j+n ∧
        ∀ f, power (move m f) n true x = put (addresses j) (f true z) := by
  induction n with
  | zero => exact Or.inl ⟨x, fun _ => rfl⟩
  | succ n ih =>
    have step (f : Pair) : power (move m f) (n+1) true x =
        pack (box m) (fun _ => f) true (binaryShift true (power (move m f) n true x)) :=
      Function.iterate_succ_apply' _ _ _
    rcases ih (by omega) with ⟨y, hy⟩ | ⟨j, z, hj, hmin, hz⟩
    · by_cases h : Hit (box m) (binaryShift true y)
      · obtain ⟨u, z, he⟩ := h
        refine Or.inr ⟨m, z, le_rfl, by omega, fun f => ?_⟩
        rw [step, hy, he, pack_in (separate m)]
        rfl
      · exact Or.inl ⟨binaryShift true y, fun f => by rw [step, hy, pack_out h]⟩
    · cases j with
      | zero => omega
      | succ j =>
        refine Or.inr ⟨j, z, by omega, by omega, fun f => ?_⟩
        rw [step, hz, left, pack_out (outside (show j ≠ m by omega) _)]

theorem bounded_power {n m : ℕ} (hn : n ≤ m) :
    Target (fun f => power (move m f) n) := by
  refine ⟨fun _ hf => power_valid (move_valid _ hf) _, ?_⟩
  intro b x
  cases b
  · rcases forward m n x with h | ⟨j, z, _, _, hz⟩
    · exact Or.inl h
    · exact Or.inr ⟨false, addresses j, z, hz⟩
  · rcases backward m n hn x with h | ⟨j, z, _, _, hz⟩
    · exact Or.inl h
    · exact Or.inr ⟨true, addresses j, z, hz⟩

theorem signed_power (m : ℕ) (n : ℤ) (hn : n.natAbs ≤ m) :
    Target (fun f => flip (decide (n < 0)) (power (move m f) n.natAbs)) := by
  have h := bounded_power hn
  exact ⟨fun f hf => (h.valid f hf).flip _, fun b x => h.call _ x⟩

#print axioms signed_power
end K2179.Wandering

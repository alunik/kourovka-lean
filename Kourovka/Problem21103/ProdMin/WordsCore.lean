import ProdMin.Reduction

namespace ProdMin
namespace Words
variable {A : Alphabet} {n k : ℕ} {u v w r : List A.I}

/-- For a segment of length d, the test depends only on the colour of its ends. -/
def Safe (n d : ℕ) : Colour → Prop
  | none => d ≠ 2
  | some (a,b,_) => n ≤ a → d ≠ b+b

structure Live (A : Alphabet) (n : ℕ) (w : List A.I) : Prop where
  ne : w ≠ []
  nd : w.Nodup
  test : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), i < j →
    Safe n (j+1-i) (A.c w[i] w[j])

/-- A surviving word can fail a test only on the full segment at exactly rank n. -/
structure Possible (A : Alphabet) (n : ℕ) (w : List A.I) : Prop where
  ne : w ≠ []
  nd : w.Nodup
  test : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), i < j →
    Safe n (j+1-i) (A.c w[i] w[j]) ∨
      (i = 0 ∧ j+1 = w.length ∧ ∃ b t, A.c w[i] w[j] = some (n,b,t))

/-- Equal halves with the prescribed orientation and position tags. -/
def Aligned (A : Alphabet) (n : ℕ) (w : List A.I) : Prop :=
  ∃ k : ℕ, 0 < k ∧ w.length = k+k ∧
    (∀ (i j : ℕ) (_ : i < k) (_ : j < k) (hi : i < w.length) (hj : k+j < w.length),
      w[i] < w[k+j]) ∧
    (∀ (i : ℕ) (_ : i < k) (hi : i < w.length) (hj : k+i < w.length),
      A.c w[i] w[k+i] = some (n,k,i+1))

/-- A non-live surviving word is represented by the empty list, the annihilator.
The empty word itself is absent from the nonunital algebra. -/
noncomputable def red (A : Alphabet) (n : ℕ) (w : List A.I) : Option (List A.I) := by
  classical
  exact if Live A n w then some w else
    if Possible A n w ∧ Aligned A n w then some [] else none

theorem Live.possible (h : Live A n w) : Possible A n w :=
  ⟨h.ne, h.nd, fun i j hi hj hlt => Or.inl (h.test i j hi hj hlt)⟩

theorem live_iff : red A n w = some w ↔ Live A n w := by
  unfold red
  split
  · simp_all
  next hl =>
    split
    next hp =>
      simp only [Option.some.injEq]
      exact iff_of_false (Ne.symm hp.1.ne) hl
    · simp [hl]

theorem possible_of_ne (h : red A n w ≠ none) : Possible A n w := by
  unfold red at h
  split at h
  next hl => exact hl.possible
  split at h
  next hp => exact hp.1
  exact (h rfl).elim

theorem Possible.next (h : Possible A n w) : Live A (n+1) w := by
  refine ⟨h.ne, h.nd, ?_⟩
  intro i j hi hj hij
  rcases h.test i j hi hj hij with hs | ⟨_, _, b, t, hc⟩
  · generalize A.c w[i] w[j] = c at hs ⊢
    rcases c with _ | ⟨a,b,t⟩
    · exact hs
    · exact fun ha => hs (Nat.le_of_succ_le ha)
  · rw [hc]
    exact fun ha => False.elim (Nat.not_succ_le_self _ ha)

theorem Possible.left (h : Possible A n (u ++ v)) (hu : u ≠ []) (hv : v ≠ []) :
    Live A n u := by
  refine ⟨hu, (List.nodup_append'.mp h.nd).1, ?_⟩
  intro i j hi hj hij
  have hv' := List.length_pos_iff.mpr hv
  have hs := h.test i j (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega) hij
  rw [List.getElem_append_left hi, List.getElem_append_left hj] at hs
  rcases hs with hs | ⟨_, he, _⟩
  · exact hs
  · rw [List.length_append] at he
    omega

theorem Possible.right (h : Possible A n (u ++ v)) (hu : u ≠ []) (hv : v ≠ []) :
    Live A n v := by
  refine ⟨hv, (List.nodup_append'.mp h.nd).2.1, ?_⟩
  intro i j hi hj hij
  have hu' := List.length_pos_iff.mpr hu
  have hs := h.test (u.length + i) (u.length + j)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hs
  rcases hs with hs | ⟨he, _⟩
  · rw [show u.length + j + 1 - (u.length + i) = j + 1 - i by omega] at hs
    simpa only [Nat.add_sub_cancel_left] using hs
  · omega

/-- Testing the edge that straddles the concatenation excludes a star. -/
theorem star_boundary (hu : u ≠ []) (hv : v ≠ [])
    (hc : ∀ i ∈ u, ∀ j ∈ v, A.c i j = none) : red A n (u ++ v) = none := by
  by_contra h
  have hu' := List.length_pos_iff.mpr hu
  have hv' := List.length_pos_iff.mpr hv
  have hs := (possible_of_ne h).test (u.length - 1) u.length
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
    hc _ (List.getElem_mem _) _ (List.getElem_mem _)] at hs
  rcases hs with hs | ⟨_, _, _, _, he⟩
  · change u.length + 1 - (u.length - 1) ≠ 2 at hs
    omega
  · contradiction

end Words

open Words

noncomputable def reduction (A : Alphabet) : Reduction A where
  red := red A
  empty := by
    intro n
    by_contra h
    exact (possible_of_ne h).ne rfl
  single := by
    intro n i
    refine live_iff.mpr ⟨by simp, List.nodup_singleton _, ?_⟩
    intro p q hp hq hpq
    simp only [List.length_singleton] at hp hq
    omega
  sq := by
    intro n i
    by_contra h
    exact List.not_nodup_pair i (possible_of_ne h).nd
  result := by
    intro n w v h
    unfold red at h
    split at h
    · exact Or.inr (Option.some.inj h).symm
    split at h
    · exact Or.inl (Option.some.inj h).symm
    · contradiction
  deadL := by
    intro n u v hu hv h
    by_contra hh
    exact h (live_iff.mpr ((possible_of_ne hh).left hu hv))
  deadR := by
    intro n u v hu hv h
    by_contra hh
    exact h (live_iff.mpr ((possible_of_ne hh).right hu hv))
  lower := by
    intro n w h
    by_contra hh
    exact h (live_iff.mpr (possible_of_ne hh).next)
  nodup := fun _ _ h => (live_iff.mp h).nd
  star := by
    intro n i w hw h
    constructor
    · apply star_boundary (by simp) hw
      intro x hx y hy
      rw [List.mem_singleton.mp hx, A.symm, h y hy]
    · apply star_boundary hw (by simp)
      intro x hx y hy
      rw [List.mem_singleton.mp hy, h x hx]

end ProdMin

import Mathlib
import Kourovka1490.SpectralCompact

/-!
# A uniform finite obstruction

All tests are triangular so that they can be used in graded quotients of
a fixed nilpotency class. In particular each test only reads entries of
the initial square of side N+1. The bound B on the possible offsets may
depend arbitrarily on the starting index of a diagonal tail.
-/

namespace Kourovka1490.Spectral
open Filter

structure Window (k D : ℕ) (B : ℕ → ℕ) (N : ℕ) {p : ℕ}
    (c : ℕ → ℕ → ZMod p) : Prop where
  step : ∀ i j, i+j+D+1 ≤ N → c i j = c (i+1) j + c i (j+1)
  higher : ∀ i j, i+j+D+k ≤ N → c i j = c (i+k) j + c i (j+k)
  alternating : ∀ i j, i+j+D ≤ N → c j i = -c i j
  jacobi : ∀ i j r, i+j+r+2*D ≤ N →
    c i j * c (i+j+D) r + c j r * c (j+r+D) i + c r i * c (r+i+D) j = 0
  witness : ∀ n, 2*(n+B n)+D ≤ N → ∃ i ≤ B n, ∃ j ≤ B n, c (i+n) (j+n) ≠ 0

theorem Window.restrict {k D N M p : ℕ} {B : ℕ → ℕ} {c : ℕ → ℕ → ZMod p}
    (h : Window k D B M c) (hn : N ≤ M) : Window k D B N c where
  step i j hi := h.step i j (hi.trans hn)
  higher i j hi := h.higher i j (hi.trans hn)
  alternating i j hi := h.alternating i j (hi.trans hn)
  jacobi i j r hi := h.jacobi i j r (hi.trans hn)
  witness n hi := h.witness n (hi.trans hn)

/-- There is one cutoff for both the characteristic and the length of the
initial square. It depends only on the two shifts, the excess order, and
the fixed function bounding the positions of the nonzero coefficients. -/
theorem finite_window {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (B : ℕ → ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      ∀ c : ℕ → ℕ → ZMod p, ¬ Window k D B N c := by
  by_contra! h
  have bad (N : ℕ) : ∃ p : ℕ, ∃ c : ℕ → ℕ → ZMod p,
      p.Prime ∧ N ≤ p ∧ Window k D B N c := by
    obtain ⟨p, hp, hN, c, hc⟩ := h N
    exact ⟨p, c, hp, hN, hc⟩
  choose p c hc using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu (m : ℕ) : ∀ᶠ s in U, m ≤ s :=
    (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)
  have hp : ∀ᶠ s in U, (p s).Prime := Eventually.of_forall fun s => (hc s).1
  have hlim : Tendsto p U atTop :=
    tendsto_atTop.2 fun m => (hu m).mono fun s hs => hs.trans (hc s).2.1
  refine ultrafilter_obstruction (c := c) (D := D) hp hlim hk ?_ ?_ ?_ ?_ ?_
  · exact fun i j => (hu _).mono fun s hs => (hc s).2.2.step i j hs
  · exact fun i j => (hu _).mono fun s hs => (hc s).2.2.higher i j hs
  · exact fun i j => (hu _).mono fun s hs => (hc s).2.2.alternating i j hs
  · exact fun i j r => (hu _).mono fun s hs => (hc s).2.2.jacobi i j r hs
  · apply fixed_witnesses B
    exact fun n => (hu _).mono fun s hs => (hc s).2.2.witness n hs

theorem finite_window_uniform {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (B : ℕ → ℕ) :
    ∃ N : ℕ, ∀ p M : ℕ, p.Prime → N ≤ p → N ≤ M →
      ∀ c : ℕ → ℕ → ZMod p, ¬ Window k D B M c := by
  obtain ⟨N, hN⟩ := finite_window hk D B
  exact ⟨N, fun p _ hp hn hm c hc => hN p hp hn c (hc.restrict hm)⟩

#print axioms ultrafilter_obstruction
#print axioms finite_window_uniform

end Kourovka1490.Spectral

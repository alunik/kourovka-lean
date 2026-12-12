import Mathlib
import Kourovka1490.SpectralCompactWindow

/-!
# Extraction from finite tails

Descending on the candidate excess order supplies a finite cutoff for
each starting index. The cutoff for the next order bounds where a witness
to the present order must occur. This turns the order array into the
finite spectral window, with no uniform spacing assumption on witnesses.
-/

namespace Kourovka1490.Spectral

/-- Absolute indices, with the cutoff excluded in each coefficient law. -/
structure Laws (B D k m : ℕ) (f : ℕ → ℕ → ℕ) {p : ℕ}
    (c : ℕ → ℕ → ZMod p) : Prop where
  step : ∀ i j, B ≤ i → B ≤ j → i+j+D+1 < m →
    c i j = c (i+1) j + c i (j+1)
  higher : ∀ i j, B ≤ i → B ≤ j → i+j+D+k < m →
    c i j = c (i+k) j + c i (j+k)
  alternating : ∀ i j, B ≤ i → B ≤ j → i+j+D < m → c j i = -c i j
  jacobi : ∀ i j r, B ≤ i → B ≤ j → B ≤ r → i+j+r+2*D < m →
    c i j * c (i+j+D) r + c j r * c (j+r+D) i + c r i * c (r+i+D) j = 0
  nonzero : ∀ i j, B ≤ i → B ≤ j → i+j+D < m → (c i j ≠ 0 ↔ f i j = D)

/-- Group-side input. The lower-order test includes the boundary. The
coefficient array need only exist on the corresponding strict interior. -/
structure Extraction (b R M p k : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  positive : ∀ i j, b ≤ i → b ≤ j → 1 ≤ f i j
  diagonal : ∀ i, b ≤ i → 2*i+R+8 ≤ M → f i i ≤ R+6
  supply : ∀ B D m, b ≤ B → 1 ≤ D → D ≤ R+6 → m ≤ M →
    (∀ i j, B ≤ i → B ≤ j → i+j+D ≤ m → D ≤ f i j) →
    ∃ c : ℕ → ℕ → ZMod p, Laws B D k m f c

variable {b R M p k B D T : ℕ} {f : ℕ → ℕ → ℕ} {c : ℕ → ℕ → ZMod p}

/-- Translating the starting index by B adds B to the excess order in
the nested bracket. -/
theorem Laws.window {A : ℕ → ℕ} (h : Laws B D k (T+B+1) f c)
    (hw : ∀ n, 2*(n+A n)+(D+B) ≤ T →
      ∃ i ≤ A n, ∃ j ≤ A n, c (i+n+B) (j+n+B) ≠ 0) :
    Window k (D+B) A T (fun i j => c (i+B) (j+B)) := by
  refine ⟨?_, ?_, ?_, ?_, hw⟩
  · intro i j hij
    have he := h.step (i+B) (j+B) (by omega) (by omega) (by omega)
    rwa [show i+B+1 = i+1+B by omega, show j+B+1 = j+1+B by omega] at he
  · intro i j hij
    have he := h.higher (i+B) (j+B) (by omega) (by omega) (by omega)
    rwa [show i+B+k = i+k+B by omega, show j+B+k = j+k+B by omega] at he
  · intro i j hij
    exact h.alternating (i+B) (j+B) (by omega) (by omega) (by omega)
  · intro i j r hij
    have he := h.jacobi (i+B) (j+B) (r+B) (by omega) (by omega) (by omega) (by omega)
    rwa [show i+B+(j+B)+D = i+j+(D+B)+B by omega,
      show j+B+(r+B)+D = j+r+(D+B)+B by omega,
      show r+B+(i+B)+D = r+i+(D+B)+B by omega] at he

/-- The order bound in this conclusion is tested only through N, however
large the ambient length M is. -/
def Excluded (b R k B D N : ℕ) : Prop :=
  ∀ M p : ℕ, p.Prime → N ≤ p → N ≤ M → ∀ f : ℕ → ℕ → ℕ, Extraction b R M p k f →
    (∀ i j, B ≤ i → B ≤ j → i+j+D ≤ N → D ≤ f i j) → False

private theorem excluded_high (hb : b ≤ B) (hd : R+6 < D) :
    ∃ N, Excluded b R k B D N := by
  refine ⟨2*B+R+8+D, ?_⟩
  intro M p _ _ hm f h hf
  have hu := h.diagonal B hb (by omega)
  have hl := hf B B le_rfl le_rfl (by omega)
  omega

private theorem excluded_step (hk : 2 ≤ k) (hb : b ≤ B) (hD : 1 ≤ D) (hd : D ≤ R+6)
    (ih : ∀ B', b ≤ B' → ∃ N, Excluded b R k B' (D+1) N) :
    ∃ N, Excluded b R k B D N := by
  choose A hA using fun n => ih (B+n) (by omega)
  obtain ⟨T, hT⟩ := finite_window hk (D+B) A
  refine ⟨T+B+1, ?_⟩
  intro M p hp hnp hnm f h hf
  obtain ⟨c, hc⟩ := h.supply B D (T+B+1) hb hD hd hnm hf
  apply hT p hp (by omega) (fun i j => c (i+B) (j+B))
  apply hc.window
  intro n hn
  have hfail : ¬ ∀ i j, B+n ≤ i → B+n ≤ j → i+j+(D+1) ≤ A n → D+1 ≤ f i j :=
    hA n M p hp (by omega) (by omega) f h
  push Not at hfail
  obtain ⟨i, j, hi, hj, hij, hlt⟩ := hfail
  have hlow := hf i j (by omega) (by omega) (by omega)
  refine ⟨i-(B+n), by omega, j-(B+n), by omega, ?_⟩
  rw [show i-(B+n)+n+B = i by omega, show j-(B+n)+n+B = j by omega]
  exact (hc.nonzero i j (by omega) (by omega) (by omega)).mpr (by omega)

theorem excluded_order (hk : 2 ≤ k) (hD : 1 ≤ D) (hb : b ≤ B) :
    ∃ N, Excluded b R k B D N := by
  suffices aux : ∀ t D, R+7 ≤ D+t → 1 ≤ D →
      ∀ B, b ≤ B → ∃ N, Excluded b R k B D N from
    aux (R+7) D (by omega) hD B hb
  intro t
  induction t with
  | zero =>
    intro d ht hd i hi
    exact excluded_high hi (by omega)
  | succ t ih =>
    intro d ht hd i hi
    by_cases hmax : d ≤ R+6
    · exact excluded_step hk hi hd hmax (ih (d+1) (by omega) (by omega))
    · exact excluded_high hi (by omega)

theorem extraction_fixed (b R : ℕ) (hk : 2 ≤ k) :
    ∃ N, ∀ M p : ℕ, p.Prime → N ≤ p → N ≤ M →
      ∀ f : ℕ → ℕ → ℕ, ¬ Extraction b R M p k f := by
  obtain ⟨N, hN⟩ := excluded_order (R := R) (b := b) (B := b) (D := 1) hk le_rfl le_rfl
  exact ⟨N, fun M p hp hnp hnm f h =>
    hN M p hp hnp hnm f h (fun i j hi hj _ => h.positive i j hi hj)⟩

/-- One length bound for all permitted higher shifts, independently of
the order array and the coefficient arrays on its various tails. -/
theorem extraction_bound (b R : ℕ) :
    ∃ N, ∀ M p k : ℕ, p.Prime → N ≤ p → N ≤ M → 2 ≤ k → k ≤ b+R+8 →
      ∀ f : ℕ → ℕ → ℕ, ¬ Extraction b R M p k f := by
  classical
  have aux (k : ℕ) : ∃ N, 2 ≤ k → ∀ M p : ℕ, p.Prime → N ≤ p → N ≤ M →
      ∀ f : ℕ → ℕ → ℕ, ¬ Extraction b R M p k f := by
    by_cases hk : 2 ≤ k
    · obtain ⟨N, hN⟩ := extraction_fixed b R hk
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun hk' => False.elim (hk hk')⟩
  choose A hA using aux
  let N := (Finset.range (b+R+9)).sup A
  refine ⟨N, ?_⟩
  intro M p k hp hnp hnm hk hmax
  have hle : A k ≤ N := Finset.le_sup (f := A) (Finset.mem_range.mpr (by omega))
  exact hA k hk M p hp (hle.trans hnp) (hle.trans hnm)

#print axioms extraction_bound

end Kourovka1490.Spectral

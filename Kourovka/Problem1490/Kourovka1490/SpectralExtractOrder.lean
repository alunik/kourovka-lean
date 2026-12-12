import Mathlib
import Kourovka1490.SpectralExtract

/-!
# From a lower bound on bracket order to the numerical obstruction

Only the truncation of an antitone family of propositions enters the numerical
argument. The exactness test for a coefficient is equivalent to failure of the
next order bound.
-/

namespace Kourovka1490.Spectral

structure RelationLaws (B D k m : ℕ) (H : ℕ → ℕ → ℕ → Prop) {p : ℕ}
    (c : ℕ → ℕ → ZMod p) : Prop where
  step : ∀ i j, B ≤ i → B ≤ j → i+j+D+1 < m →
    c i j = c (i+1) j + c i (j+1)
  higher : ∀ i j, B ≤ i → B ≤ j → i+j+D+k < m →
    c i j = c (i+k) j + c i (j+k)
  alternating : ∀ i j, B ≤ i → B ≤ j → i+j+D < m → c j i = -c i j
  jacobi : ∀ i j r, B ≤ i → B ≤ j → B ≤ r → i+j+r+2*D < m →
    c i j * c (i+j+D) r + c j r * c (j+r+D) i + c r i * c (r+i+D) j = 0
  nonzero : ∀ i j, B ≤ i → B ≤ j → i+j+D < m → (c i j ≠ 0 ↔ ¬ H i j (D+1))

variable {b R M p k : ℕ}

theorem extraction_of_relation {H : ℕ → ℕ → ℕ → Prop}
    (mono : ∀ i j, Antitone (H i j))
    (positive : ∀ i j, b ≤ i → b ≤ j → H i j 1)
    (diagonal : ∀ i, b ≤ i → 2*i+R+8 ≤ M → ¬ H i i (R+7))
    (supply : ∀ B D m, b ≤ B → 1 ≤ D → D ≤ R+6 → m ≤ M →
      (∀ i j, B ≤ i → B ≤ j → i+j+D ≤ m → H i j D) →
      ∃ c : ℕ → ℕ → ZMod p, RelationLaws B D k m H c) :
    ∃ f : ℕ → ℕ → ℕ, Extraction b R M p k f := by
  classical
  let f (i j : ℕ) := Nat.findGreatest (H i j) (R+8)
  have hs (i j : ℕ) (hi : b ≤ i) (hj : b ≤ j) : H i j (f i j) :=
    Nat.findGreatest_spec (show 1 ≤ R+8 by omega) (positive i j hi hj)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact fun i j hi hj =>
      Nat.le_findGreatest (show 1 ≤ R+8 by omega) (positive i j hi hj)
  · intro i hi hM
    by_contra! hn
    exact diagonal i hi hM (mono i i (show R+7 ≤ f i i by omega) (hs i i hi hi))
  · intro B D m hB hD hd hm hlow
    have hrel (i j : ℕ) (hi : B ≤ i) (hj : B ≤ j) (hij : i+j+D ≤ m) : H i j D :=
      mono i j (hlow i j hi hj hij) (hs i j (hB.trans hi) (hB.trans hj))
    obtain ⟨c, hc⟩ := supply B D m hB hD hd hm hrel
    refine ⟨c, hc.step, hc.higher, hc.alternating, hc.jacobi, ?_⟩
    intro i j hi hj hij
    rw [hc.nonzero i j hi hj hij]
    have hle := hlow i j hi hj hij.le
    constructor
    · intro hn
      by_contra he
      exact hn (mono i j (show D+1 ≤ f i j by omega) (hs i j (hB.trans hi) (hB.trans hj)))
    · intro he hn
      have hlt : D+1 ≤ f i j :=
        Nat.le_findGreatest (show D+1 ≤ R+8 by omega) hn
      omega

noncomputable def cutoff (b R : ℕ) : ℕ := Classical.choose (extraction_bound b R)

theorem cutoff_forbids (hp : p.Prime) (hnp : cutoff b R ≤ p) (hnm : cutoff b R ≤ M)
    (hk : 2 ≤ k) (hk' : k ≤ b+R+8) {f : ℕ → ℕ → ℕ} : ¬ Extraction b R M p k f :=
  Classical.choose_spec (extraction_bound b R) M p k hp hnp hnm hk hk' f

end Kourovka1490.Spectral

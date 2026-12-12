import K2180.InflationBands

/-! Transport of the two chains of cuts at every sufficiently
well-matched window, in either orientation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Set K2179.Recurrence K2179.Baseline
open K2179.Localized (Site shift_cancel)
open K2179.Selectors (word_shrink)
open Transport (Markers)
open Local (Sites Law label shifted_rule shifted mem_shifted)
variable {C : Sites} {D : ℤ} {r : ℕ} {P : Local.Pair C D r} {M : Markers P}
variable {f g : ℝ ≃o ℝ} {R : ℝ}

def markerRadius (P : Local.Pair C D r) := 2 * (-P.k).natAbs + P.U.radius

theorem marker_at {n : ℕ} (hs : markerRadius P ≤ n) (i : ℤ) {p : Site}
    (h : label n (M.mark i) = label n p) : ∃ j, M.pos j = p.1 := by
  have e := (shifted_rule P.U.rule (-P.k)) (M.mark i) p (word_shrink h hs)
  have hm : M.mark i ∈ shifted P.U.T (-P.k) := (mem_shifted _).mpr (M.u i).property
  have hp : p ∈ shifted P.U.T (-P.k) := e.mp hm
  apply (M.covers _).mp
  refine ⟨⟨K2179.Localized.shift (-(-P.k)) p,hp⟩,?_⟩
  change (K2179.Localized.shift (-P.k) (K2179.Localized.shift (-(-P.k)) p)).1 = p.1
  rw [shift_cancel]

theorem straight_marker {n : ℕ} (hs : markerRadius P ≤ n) (i : ℤ) {k : ℤ}
    (h : Straight ternary n (2*M.pos i) (2*k)) : ∃ j, M.pos j = k := by
  apply marker_at (M := M) hs i (p := (k,(M.mark i).2))
  rw [label_iff]
  simpa only [Markers.pos,↓reduceIte] using h

theorem reverse_marker {n : ℕ} (hs : markerRadius P ≤ n) (i : ℤ) {k : ℤ}
    (h : Reversed ternary n (2*M.pos i) (2*k)) : ∃ j, M.pos j = k := by
  apply marker_at (M := M) hs i (p := (k,!(M.mark i).2))
  rw [label_iff]
  have ne : (M.mark i).2 ≠ !(M.mark i).2 := by cases (M.mark i).2 <;> decide
  rw [ite_eq_right ne]
  exact h

def Tracks (a b : ℤ → ℝ) (j : Perm) (x K : ℝ) :=
  ∀ n, |a n - x| ≤ K → ∃ m, a m = j (a n) ∧ b m = j (b n)

namespace Bands
variable (a : Bands M R f) (b : Bands M R g)

theorem near (i n : ℤ) (e : n = 2*i ∨ n = 2*i+1) :
    |M.t i - a.values n| ≤ R := by
  rcases e with rfl|rfl
  · rw [a.even]
    obtain ⟨l,h⟩ := (a.lo i).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [a.odd]
    obtain ⟨l,h⟩ := (a.hi i).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {n N : ℕ} {K : ℝ} {p q k : ℤ}

theorem close (hN : 2*(R+K) ≤ (N:ℝ)) (i m : ℤ) (e : m = 2*i ∨ m = 2*i+1)
    (hx : |a.values m - (p:ℝ)/2| ≤ K) : (2*M.pos i-p).natAbs ≤ N := by
  apply close_grid _ hN
  rw [Int.cast_mul,Int.cast_ofNat, mul_comm (2:ℝ),mul_div_cancel_right₀ _ (by norm_num)]
  exact (abs_sub_le _ _ _).trans (add_le_add (a.near i m e) hx)

theorem track_tr (hf : RuleAt ternary f R n) (hg : RuleAt ternary g R n)
    (hs : markerRadius P ≤ n) (hN : 2*(R+K) ≤ (N:ℝ))
    (e : Straight ternary (N+n) p q) (hk : q = p+2*k) :
    Tracks a.values b.values (tr k) (p/2) K := by
  intro m hm
  obtain ⟨i,hi⟩ : ∃ i : ℤ, m = 2*i ∨ m = 2*i+1 := ⟨m/2,by omega⟩
  have l := a.close hN _ _ hi hm
  have t := straight_near e hk (Nat.add_le_add_right l n)
  rw [show 2*M.pos i+2*k = 2*(M.pos i+k) by omega] at t
  obtain ⟨j,hj⟩ := straight_marker hs i t
  have w : Straight ternary n (2*M.pos i) (2*M.pos j) := by rw [hj]; exact t
  have u := a.straight hf w
  have v := b.straight hg w
  rw [show M.pos j-M.pos i = k by omega] at u v
  rcases hi with rfl|rfl
  · refine ⟨2*j,?_⟩
    rw [a.even,b.even,a.even,b.even]
    exact ⟨u.1,v.1⟩
  · refine ⟨2*j+1,?_⟩
    rw [a.odd,b.odd,a.odd,b.odd]
    exact ⟨u.2,v.2⟩

theorem track_rf (hf : RuleAt ternary f R n) (hg : RuleAt ternary g R n)
    (hs : markerRadius P ≤ n) (hN : 2*(R+K) ≤ (N:ℝ))
    (e : Reversed ternary (N+n) p q) (hk : q = 2*k-p) :
    Tracks a.values b.values (rf k) (p/2) K := by
  intro m hm
  obtain ⟨i,hi⟩ : ∃ i : ℤ, m = 2*i ∨ m = 2*i+1 := ⟨m/2,by omega⟩
  have l := a.close hN _ _ hi hm
  have t := reverse_near e hk (Nat.add_le_add_right l n)
  rw [show 2*k-2*M.pos i = 2*(k-M.pos i) by omega] at t
  obtain ⟨j,hj⟩ := reverse_marker hs i t
  have w : Reversed ternary n (2*M.pos i) (2*M.pos j) := by rw [hj]; exact t
  have u := a.reversed hf w
  have v := b.reversed hg w
  rw [show M.pos j+M.pos i = k by omega] at u v
  rcases hi with rfl|rfl
  · refine ⟨2*j+1,?_⟩
    rw [a.odd,b.odd,a.even,b.even]
    exact ⟨u.2,v.2⟩
  · refine ⟨2*j,?_⟩
    rw [a.even,b.even,a.odd,b.odd]
    exact ⟨u.1,v.1⟩

end Bands
#print axioms Bands.track_tr
#print axioms Bands.track_rf
end K2180.Inflation

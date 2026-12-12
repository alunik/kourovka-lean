import Kourovka1324.Base

open Filter Topology Set
noncomputable section
namespace K1324.Peel
universe u

variable {G : Type u} [Group G]

/-- One row of a trace has the residual input and the center used at that stage.
An unused stage uses the identity as its center. -/
structure Trace (G : Type u) [Group G] [TopologicalSpace G] where
  r : ℕ → G → G
  d : ℕ → G → G
  start : ∀ x, r 0 x = x
  step : ∀ n x, r (n+1) x = (d n (r n x))⁻¹ * r n x
  one : ∀ n, d n 1 = 1
  inv : ∀ n x, d n x⁻¹ = (d n x)⁻¹
  comm : ∀ n x, Commute (d n x) ((d n x)⁻¹ * x)
  near : ∀ n x, ∀ᶠ y in 𝓝 (1 : G), d n (x * y) = d n x

open Classical in
def letter (t : G) : List Bool :=
  if t⁻¹ = t then [] else [decide (WellOrderingRel t t⁻¹)]

theorem letter_one : letter (1 : G) = [] := by
  simp [letter]

theorem letter_empty (t : G) : letter t = [] ↔ t⁻¹ = t := by
  unfold letter
  split <;> simp_all

theorem letter_inv (t : G) : letter t⁻¹ = (letter t).map Bool.not := by
  classical
  rcases trichotomous_of WellOrderingRel t t⁻¹ with h|h|h
  · have hn : t ≠ t⁻¹ := by
      intro he
      exact asymm h (by simpa only [← he] using h)
    simp [letter, hn, Ne.symm hn, h, asymm h]
  · simp only [letter, inv_inv, ite_eq_left h, ite_eq_left h.symm, List.map_nil]
  · have hn : t⁻¹ ≠ t := by
      intro he
      exact asymm h (by simpa only [he] using h)
    simp [letter, hn, Ne.symm hn, h, asymm h]

namespace Trace
variable [TopologicalSpace G] (T : Trace G)

def prefixWord : ℕ → G → List Bool
  | 0, _ => []
  | n + 1, x => prefixWord n x ++ letter (T.d n (T.r n x))

theorem factor (n : ℕ) (x : G) : T.r n x = T.r (n+1) x * T.d n (T.r n x) := by
  rw [T.step, ← (T.comm n (T.r n x)).eq, mul_inv_cancel_left]

theorem skip (n : ℕ) (x : G) (h : T.d n (T.r n x) = 1) :
    T.r (n+1) x = T.r n x := by
  simp [T.step, h]

theorem stable {n : ℕ} {x : G} (hx : T.r n x = 1) {m : ℕ} (hm : n ≤ m) :
    T.r m x = 1 ∧ T.prefixWord m x = T.prefixWord n x := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hx, rfl⟩
  | succ m _ ih =>
    simp [T.step, prefixWord, ih.1, T.one, letter_one, ih.2]

theorem invert (n : ℕ) (x : G) :
    T.r n x⁻¹ = (T.r n x)⁻¹ ∧ T.prefixWord n x⁻¹ = (T.prefixWord n x).map Bool.not := by
  induction n with
  | zero => simp [T.start, prefixWord]
  | succ n ih =>
    have hc : Commute (T.d n (T.r n x)) (T.r n x)⁻¹ := by
      apply Commute.inv_right
      let t := T.d n (T.r n x)
      have he : T.r n x = t * (t⁻¹ * T.r n x) := (mul_inv_cancel_left ..).symm
      exact (show Commute t (T.r n x) from by
        conv_rhs => rw [he]
        exact (Commute.refl _).mul_right (T.comm n (T.r n x)))
    constructor
    · rw [T.step, T.step, ih.1, T.inv, inv_inv, mul_inv_rev, inv_inv]
      exact hc.eq
    · simp only [prefixWord, ih.1, ih.2, T.inv, letter_inv, List.map_append]

theorem unlabelled (n : ℕ) (x : G) (hw : T.prefixWord n x = [])
    (hr : (T.r n x)⁻¹ = T.r n x) : x⁻¹ = x := by
  induction n with
  | zero => simpa only [T.start] using hr
  | succ n ih =>
    rw [prefixWord, List.append_eq_nil_iff, letter_empty] at hw
    apply ih hw.1
    have h := (T.invert n x).1
    have h' : T.r (n+1) x⁻¹ = T.r (n+1) x := (T.invert _ _).1.trans hr
    calc
      (T.r n x)⁻¹ = T.r n x⁻¹ := h.symm
      _ = T.r (n+1) x⁻¹ * T.d n (T.r n x⁻¹) := T.factor n _
      _ = T.r (n+1) x * T.d n (T.r n x) := by rw [h', h, T.inv, hw.2]
      _ = T.r n x := (T.factor n _).symm

theorem perturb (n : ℕ) (x : G) :
    ∀ᶠ y in 𝓝 (1 : G), T.r n (x*y) = T.r n x * y ∧
      T.prefixWord n (x*y) = T.prefixWord n x := by
  induction n with
  | zero => simp [T.start, prefixWord]
  | succ n ih =>
    filter_upwards [ih, T.near n (T.r n x)] with y hy ht
    simp only [T.step, prefixWord, hy.1, hy.2, ht, mul_assoc, and_self]

theorem append_later {n : ℕ} {x y : G} (hr : T.r n (x*y) = T.r n y)
    (hw : T.prefixWord n (x*y) = T.prefixWord n x ++ T.prefixWord n y)
    {m : ℕ} (hm : n ≤ m) :
    T.r m (x*y) = T.r m y ∧
      T.prefixWord m (x*y) = T.prefixWord n x ++ T.prefixWord m y := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hr, hw⟩
  | succ m _ ih =>
    simp only [T.step, prefixWord, ih.1, ih.2, List.append_assoc, and_self]

theorem hasCode (done : ∀ x, ∃ n, T.r n x = 1) : HasCode G := by
  choose N hN using done
  let c : G → List Bool := fun x => T.prefixWord (N x) x
  have evalAt : ∀ (x : G) (n : ℕ), T.r n x = 1 → c x = T.prefixWord n x := by
    intro x n hx
    rcases le_total (N x) n with h|h
    · exact (T.stable (hN x) h).2.symm
    · exact (T.stable hx h).2
  have invC : ∀ x, c x⁻¹ = (c x).map Bool.not := by
    intro x
    rw [evalAt x⁻¹ (N x) (by rw [(T.invert _ _).1, hN, inv_one])]
    exact (T.invert _ _).2
  refine ⟨c, evalAt 1 0 (T.start _), ?_, invC, ?_⟩
  · intro x
    rw [← inv_eq_iff_mul_eq_one]
    constructor
    · intro hw
      exact T.unlabelled (N x) x hw (by rw [hN, inv_one])
    · intro he
      have hc := invC x
      rw [he] at hc
      cases h : c x with
      | nil => rfl
      | cons b bs => cases b <;> simp [h] at hc
  · intro x
    let n := N x
    have h1 := T.stable (x := 1) (n := 0) (T.start 1) (Nat.zero_le n)
    filter_upwards [T.perturb n x, T.perturb n 1] with y hxy hy
    rw [one_mul, h1.1, one_mul, h1.2, prefixWord] at hy
    have hr : T.r n (x*y) = T.r n y := by
      rw [hxy.1, show T.r n x = 1 from hN x, one_mul, hy.1]
    have hw : T.prefixWord n (x*y) = T.prefixWord n x ++ T.prefixWord n y := by
      rw [hxy.2, hy.2, List.append_nil]
    let m := max n (N y)
    have ext := T.append_later hr hw (show n ≤ m from le_max_left ..)
    have last : T.r m y = 1 := (T.stable (hN y) (show N y ≤ m from le_max_right ..)).1
    rw [evalAt (x*y) m (ext.1.trans last), evalAt y m last]
    exact ext.2

end Trace
end K1324.Peel

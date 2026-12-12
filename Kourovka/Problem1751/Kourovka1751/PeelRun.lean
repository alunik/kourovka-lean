import Kourovka1751.PeelPairing

open Filter Topology Set
noncomputable section
namespace K1751.Peel
universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A complementary word code with a neighborhood extension property. -/
def Splice (P : Pairing G) : Prop :=
  ∃ c : G → List Bool,
    (∀ x, c x = [] → P.f x = x) ∧
    (∀ x, c (P.f x) = (c x).map Bool.not) ∧
    ∀ x, ∀ U ∈ 𝓝 x, ∀ᶠ v in 𝓝 (1 : G), ∃ y ∈ U, c y = c x ++ c v

/-- One row of a trace has the residual input and the center used at that stage.
An unused stage uses the identity as its center. -/
structure Trace (P : Pairing G) where
  r : ℕ → G → G
  d : ℕ → G → G
  start : ∀ x, r 0 x = x
  step : ∀ n x, r (n+1) x = P.cut (d n (r n x)) (r n x)
  one : ∀ n, d n 1 = 1
  symm : ∀ n x, d n (P.f x) = P.f (d n x)
  pair : ∀ n x, P.cut (P.f (d n x)) (P.f x) = P.f (P.cut (d n x) x)
  near : ∀ n x, ∀ᶠ y in 𝓝 x, d n y = d n x

open Classical in
def letter (P : Pairing G) (t : G) : List Bool :=
  if P.f t = t then [] else [decide (WellOrderingRel t (P.f t))]

theorem letter_one (P : Pairing G) : letter P 1 = [] := by
  simp [letter, P.one]

theorem letter_empty (P : Pairing G) (t : G) : letter P t = [] ↔ P.f t = t := by
  unfold letter
  split <;> simp_all

theorem letter_symm (P : Pairing G) (t : G) :
    letter P (P.f t) = (letter P t).map Bool.not := by
  classical
  rcases trichotomous_of WellOrderingRel t (P.f t) with h|h|h
  · have hn : t ≠ P.f t := by
      intro he
      exact asymm h (by simpa only [← he] using h)
    simp [letter, P.invol, hn, Ne.symm hn, h, asymm h]
  · simp only [letter, P.invol, ite_eq_left h, ite_eq_left h.symm, List.map_nil]
  · have hn : P.f t ≠ t := by
      intro he
      exact asymm h (by simpa only [he] using h)
    simp [letter, P.invol, hn, Ne.symm hn, h, asymm h]

namespace Trace
variable {P : Pairing G} (T : Trace P)

def prefixWord : ℕ → G → List Bool
  | 0, _ => []
  | n + 1, x => prefixWord n x ++ letter P (T.d n (T.r n x))

theorem skip (n : ℕ) (x : G) (h : T.d n (T.r n x) = 1) :
    T.r (n+1) x = T.r n x := by
  simp [T.step, h, P.atOne]

theorem stable {n : ℕ} {x : G} (hx : T.r n x = 1) {m : ℕ} (hm : n ≤ m) :
    T.r m x = 1 ∧ T.prefixWord m x = T.prefixWord n x := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hx, rfl⟩
  | succ m _ ih =>
    simp [T.step, prefixWord, ih.1, T.one, letter_one, ih.2, P.atOne]

theorem equivariant (n : ℕ) (x : G) :
    T.r n (P.f x) = P.f (T.r n x) ∧
    T.prefixWord n (P.f x) = (T.prefixWord n x).map Bool.not := by
  induction n with
  | zero => simp [T.start, prefixWord]
  | succ n ih =>
    constructor
    · rw [T.step, T.step, ih.1, T.symm, T.pair]
    · simp only [prefixWord, ih.1, ih.2, T.symm, letter_symm, List.map_append]

theorem unlabelled (n : ℕ) (x : G) (hw : T.prefixWord n x = [])
    (hr : P.f (T.r n x) = T.r n x) : P.f x = x := by
  induction n with
  | zero => simpa only [T.start] using hr
  | succ n ih =>
    rw [prefixWord, List.append_eq_nil_iff, letter_empty] at hw
    apply ih hw.1
    apply P.cut_inj (T.d n (T.r n x))
    rw [T.step, ← T.pair, hw.2] at hr
    exact hr

/-- At each finite stage every nearby residual can be lifted without
changing any of the letters already written. -/
theorem perturb [IsTopologicalGroup G] (n : ℕ) (x : G) (U : Set G) (hu : U ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 (T.r n x), ∃ y ∈ U, T.r n y = v ∧
      T.prefixWord n y = T.prefixWord n x := by
  induction n with
  | zero =>
    rw [T.start]
    filter_upwards [hu] with v hv
    exact ⟨v, hv, T.start _, rfl⟩
  | succ n ih =>
    rw [T.step]
    filter_upwards [P.lift (T.d n (T.r n x)) (T.r n x) _
      (ih.and (T.near n (T.r n x)))] with v hv
    obtain ⟨z, ⟨⟨y, hy, hry, hwy⟩, hz⟩, hcut⟩ := hv
    exact ⟨y, hy, by rw [T.step, hry, hz, hcut], by rw [prefixWord, prefixWord, hry, hz, hwy]⟩

theorem idle (n : ℕ) :
    ∀ᶠ v in 𝓝 (1 : G), T.r n v = v ∧ T.prefixWord n v = [] := by
  induction n with
  | zero => simp [T.start, prefixWord]
  | succ n ih =>
    filter_upwards [ih, T.near n 1] with v hv ht
    simp [prefixWord, T.step, hv.1, hv.2, ht, T.one, P.atOne, letter_one]

theorem append_later {n : ℕ} {x y z : G} (hr : T.r n z = T.r n y)
    (hw : T.prefixWord n z = T.prefixWord n x ++ T.prefixWord n y)
    {m : ℕ} (hm : n ≤ m) :
    T.r m z = T.r m y ∧
      T.prefixWord m z = T.prefixWord n x ++ T.prefixWord m y := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hr, hw⟩
  | succ m _ ih =>
    simp only [T.step, prefixWord, ih.1, ih.2, List.append_assoc, and_self]

theorem hasCode [IsTopologicalGroup G] (done : ∀ x, ∃ n, T.r n x = 1) : Splice P := by
  choose N hN using done
  let c : G → List Bool := fun x => T.prefixWord (N x) x
  have evalAt : ∀ (x : G) (n : ℕ), T.r n x = 1 → c x = T.prefixWord n x := by
    intro x n hx
    rcases le_total (N x) n with h|h
    · exact (T.stable (hN x) h).2.symm
    · exact (T.stable hx h).2
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hw
    exact T.unlabelled (N x) x hw (by rw [hN, P.one])
  · intro x
    rw [evalAt (P.f x) (N x) (by rw [(T.equivariant _ _).1, hN, P.one])]
    exact (T.equivariant _ _).2
  · intro x U hu
    let n := N x
    have h := T.perturb n x U hu
    rw [show T.r n x = 1 from hN x] at h
    filter_upwards [h, T.idle n] with y hy hi
    obtain ⟨z, hz, hr, hw⟩ := hy
    refine ⟨z,hz,?_⟩
    have hr' : T.r n z = T.r n y := hr.trans hi.1.symm
    have hw' : T.prefixWord n z = T.prefixWord n x ++ T.prefixWord n y := by
      rw [hw, hi.2, List.append_nil]
    let m := max n (N y)
    have ext := T.append_later hr' hw' (show n ≤ m from le_max_left ..)
    have last : T.r m y = 1 := (T.stable (hN y) (show N y ≤ m from le_max_right ..)).1
    rw [evalAt z m (ext.1.trans last), evalAt y m last]
    exact ext.2

end Trace
end K1751.Peel

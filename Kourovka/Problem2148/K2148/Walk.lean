import K2148.Metric

/-! Parameterized walks and geodesics for a discrete Cayley metric. -/
namespace K2148.Cay

variable {G : Type} [Group G] (X : Cay G)

/-- A walk on the integer interval from 0 through L, with repeated points allowed. -/
def Walk (p : ℕ → G) (L : ℕ) : Prop := ∀ i < L, X.d (p i) (p (i+1)) ≤ 1

def Geo (p : ℕ → G) (L : ℕ) : Prop := X.Walk p L ∧ X.d (p 0) (p L) = L

theorem geodesic (a b : G) :
    ∃ p, X.Geo p (X.d a b) ∧ p 0 = a ∧ p (X.d a b) = b := by
  suffices ∀ n : ℕ, ∀ x y : G, X.d x y = n → ∃ p, X.Geo p n ∧ p 0 = x ∧ p n = y from
    this _ a b rfl
  intro n
  induction n with
  | zero =>
    intro x y h
    exact ⟨fun _ => x, ⟨by intro i hi; omega, X.self x⟩, rfl, X.sep h⟩
  | succ n ih =>
    intro x y h
    obtain ⟨z, hxz, hzy⟩ := X.split x y 1 (by omega)
    obtain ⟨p, hp, hp0, hpn⟩ := ih z y (by omega)
    let q : ℕ → G := fun i => if i = 0 then x else p (i-1)
    have hq0 : q 0 = x := by simp [q]
    have hqs (i : ℕ) : q (i + 1) = p i := by simp [q]
    refine ⟨q, ⟨?_, ?_⟩, hq0, (hqs n).trans hpn⟩
    · intro i hi
      cases i with
      | zero => rw [hq0, hqs, hp0, hxz]
      | succ i =>
        rw [hqs, hqs]
        exact hp.1 i (by omega)
    · rw [hq0, hqs, hpn, h]

variable {X} {p : ℕ → G} {L : ℕ}

theorem Walk.dist (hp : X.Walk p L) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    X.d (p i) (p j) ≤ j-i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this, X.self]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he, X.self]
    · have := ih (by omega) (by omega)
      have := X.tri (p i) (p j) (p (j+1))
      have := hp j hj
      omega

theorem Geo.dist (hp : X.Geo p L) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    X.d (p i) (p j) = j-i := by
  have := hp.1.dist hij hj
  have := hp.1.dist (Nat.zero_le i) (hij.trans hj)
  have := hp.1.dist hj le_rfl
  have := X.tri (p 0) (p i) (p L)
  have := X.tri (p i) (p j) (p L)
  have := hp.2
  omega

theorem Geo.subpath (hp : X.Geo p L) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    X.Geo (fun k => p (i+k)) (j-i) := by
  constructor
  · intro k hk
    exact hp.1 (i+k) (by omega)
  · simp only [Nat.add_zero, Nat.add_sub_of_le hij]
    exact hp.dist hij hj

theorem Geo.between (hp : X.Geo p L) {i : ℕ} (hi : i ≤ L) :
    X.Between (p 0) (p L) (p i) := by
  unfold Between
  rw [hp.dist (Nat.zero_le i) hi, hp.dist hi le_rfl, hp.2]
  omega

theorem Geo.start_dist (hp : X.Geo p L) {i : ℕ} (hi : i ≤ L) :
    X.d (p 0) (p i) = i := by simpa using hp.dist (Nat.zero_le i) hi

theorem geodesic_through (X : Cay G) {a b z : G} (hz : X.Between a b z) :
    ∃ p, X.Geo p (X.d a b) ∧ p 0 = a ∧ p (X.d a b) = b ∧ p (X.d a z) = z := by
  obtain ⟨p, hp, hp0, hpz⟩ := X.geodesic a z
  obtain ⟨q, hq, hq0, hqb⟩ := X.geodesic z b
  unfold Between at hz
  let r : ℕ → G := fun i => if i ≤ X.d a z then p i else q (i-X.d a z)
  have left (i : ℕ) (h : i ≤ X.d a z) : r i = p i := by simp [r, h]
  have right (i : ℕ) (h : X.d a z ≤ i) : r i = q (i-X.d a z) := by
    rcases h.eq_or_lt with h | h
    · subst i
      simp [r, hpz, hq0]
    · simp [r, Nat.not_le.mpr h]
  have hr0 : r 0 = a := (left 0 (Nat.zero_le _)).trans hp0
  have hrb : r (X.d a b) = b := by
    rw [right _ (by omega), show X.d a b - X.d a z = X.d z b by omega, hqb]
  refine ⟨r, ⟨?_, by rw [hr0, hrb]⟩, hr0, hrb, (left _ le_rfl).trans hpz⟩
  intro i hi
  by_cases h : i < X.d a z
  · rw [left _ (by omega), left _ (by omega)]
    exact hp.1 i h
  · rw [right _ (by omega), right _ (by omega),
      show i+1-X.d a z = i-X.d a z+1 by omega]
    exact hq.1 _ (by omega)

variable {Y : Cay G} {H : Subgroup G}

theorem Shortcuts.le (hs : X.Shortcuts Y H) (a b : G) : Y.d a b ≤ X.d a b := by
  obtain ⟨p, hp, hp0, hpb⟩ := X.geodesic a b
  have hw : Y.Walk p (X.d a b) := fun i hi => (hs _ _).mpr (.inl (hp.1 i hi))
  simpa only [hp0, hpb, Nat.sub_zero] using hw.dist (Nat.zero_le (X.d a b)) le_rfl

/-- An original geodesic visits every intermediate integer distance
from its starting point in the shortcut metric. -/
theorem Shortcuts.intermediate (hs : X.Shortcuts Y H) (a b : G) (r : ℕ) (hr : r ≤ Y.d a b) :
    ∃ z, X.Between a b z ∧ Y.d a z = r := by
  obtain ⟨p, hp, hp0, hpb⟩ := X.geodesic a b
  suffices ∀ j ≤ X.d a b, r ≤ Y.d a (p j) → ∃ z, X.Between a b z ∧ Y.d a z = r by
    exact this _ le_rfl (by rw [hpb]; exact hr)
  intro j
  induction j with
  | zero =>
    intro _ hj
    rw [hp0, Y.self] at hj
    exact ⟨a, by simp [Between, X.self], by rw [Y.self]; omega⟩
  | succ j ih =>
    intro hj hd
    by_cases h : r ≤ Y.d a (p j)
    · exact ih (by omega) h
    · have := Y.tri a (p j) (p (j+1))
      have := (hs _ _).mpr (.inl (hp.1 j hj))
      exact ⟨p (j+1), by simpa only [hp0,hpb] using hp.between hj, by omega⟩

end K2148.Cay

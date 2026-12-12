import K937.TowerBase

/-! Passing fixed and moved vectors up the tower. -/

namespace K937.Tower
variable {P : Type} [Group P] [TopologicalSpace P] {c : Chain P} (T : Tower c)

private theorem ge_congr {F : DV} {x y : F.K} {j : ℤ} (h : F.Ge (x-y) j) :
    F.Ge x j ↔ F.Ge y j := by
  constructor
  · intro hx
    have hh := F.ge_sub hx h
    rwa [sub_sub_cancel] at hh
  · intro hy
    have hh := F.ge_add h hy
    rwa [sub_add_cancel] at hh

private theorem ge_act (n : ℕ) (p : P) {x : (T.D n).K} {j : ℤ} (hx : (T.D n).Ge x j) :
    (T.D n).Ge ((T.A n).ρ (c.proj n p) x) j := by
  rcases hx with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rwa [(T.A n).iso])

private theorem ge_norm (n : ℕ) (x : (T.D (n+1)).K) (j : ℤ) :
    (T.D n).Ge (T.N n x) j ↔ (T.D (n+1)).Ge x j := by
  by_cases hx : x = 0
  · simp [hx, DV.Ge]
  have hn := (map_ne_zero (T.N n)).mpr hx
  simp only [DV.Ge, hn, hx, T.iso n x hx]

/-- To the available precision, the norm detects whether an element is fixed. -/
private theorem ge_shift (n : ℕ) (p : P) (x : (T.D (n+1)).K) (j : ℤ)
    (hj : j ≤ T.r n) (hx : (T.D (n+1)).Ge x (-T.r n)) :
    (T.D (n+1)).Ge ((T.A (n+1)).ρ (c.proj (n+1) p) x - x) j ↔
    (T.D n).Ge ((T.A n).ρ (c.proj n p) (T.N n x) - T.N n x) j := by
  rw [← T.ge_norm, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
  have ha := T.approx n _ _ (T.ge_act (n+1) p hx) hx
  rw [T.equiv, c.compat] at ha
  exact ge_congr ((T.D n).ge_mono ha hj)

theorem fixed (i n : ℕ) (hin : i ≤ n) (p : P) (hp : c.proj i p = 1)
    (x : (T.D n).K) (hx : (T.D n).Ge x (-(i : ℤ))) :
    (T.D n).Ge ((T.A n).ρ (c.proj n p) x - x) i := by
  induction n, hin using Nat.le_induction with
  | base =>
    rw [hp, map_one]
    change (T.D i).Ge (x - x) i
    rw [sub_self]
    exact (T.D i).ge_zero _
  | succ n hin ih =>
    have hr := T.pos n
    apply (T.ge_shift n p x i (by omega) ((T.D (n+1)).ge_mono hx (by omega))).mpr
    exact ih _ ((T.ge_norm n x _).mpr hx)

/-- Every integral element has a preimage up to the available precision.
At order m the only possible missing residue is the leading digit of a
uniformizer to the m-th power. -/
private theorem lift_integral (n m : ℕ) (hm : (m : ℤ) ≤ T.r n)
    (x : (T.D n).K) (hx : (T.D n).Ge x 0) :
    ∃ y : (T.D (n+1)).K, (T.D (n+1)).Ge y 0 ∧ (T.D n).Ge (T.N n y - x) m := by
  induction m with
  | zero =>
    refine ⟨0, (T.D (n+1)).ge_zero _, ?_⟩
    simpa using hx
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := ih (by omega)
    by_cases h : (T.D n).Ge (T.N n y - x) (↑(m+1 : ℕ))
    · exact ⟨y,hy,h⟩
    have he₀ : T.N n y - x ≠ 0 := fun h₀ => h (Or.inl h₀)
    have hev : (T.D n).v (T.N n y - x) = m := by
      have lo := Or.resolve_left he he₀
      have hi : ¬ (↑(m+1 : ℕ) : ℤ) ≤ (T.D n).v (T.N n y - x) := fun hh => h (Or.inr hh)
      omega
    obtain ⟨t,ht,hv⟩ := (T.D (n+1)).unif
    let z := t^m
    have hz : z ≠ 0 := pow_ne_zero _ ht
    have hzv : (T.D (n+1)).v z = m := by
      rw [show z = t^m from rfl, (T.D (n+1)).pow ht, hv, mul_one]
    have hz₀ : (T.D (n+1)).Ge z 0 := Or.inr (by omega)
    refine ⟨y + z, (T.D (n+1)).ge_add hy hz₀, ?_⟩
    have hc : (T.D n).Ge (T.N n y - x + T.N n z) (↑(m+1 : ℕ)) := by
      have hh := (T.D n).res he₀ ((map_ne_zero (T.N n)).mpr hz)
        (hev.trans ((T.iso n z hz).trans hzv).symm)
      exact hh.imp_right (by omega)
    have ha := T.approx n y z ((T.D (n+1)).ge_mono hy (by omega))
      ((T.D (n+1)).ge_mono hz₀ (by omega))
    have hh := (T.D n).ge_add ((T.D n).ge_mono ha hm) hc
    rwa [show T.N n (y+z) - (T.N n y + T.N n z) + (T.N n y - x + T.N n z) =
      T.N n (y+z) - x by abel] at hh

theorem moved (i n : ℕ) (hin : i ≤ n) (p : P) (hp : c.proj i p ≠ 1) :
    ∃ x : (T.D n).K, (T.D n).Ge x 0 ∧
      ¬ (T.D n).Ge ((T.A n).ρ (c.proj n p) x - x) (T.r i) := by
  induction n, hin using Nat.le_induction with
  | base => exact T.detect i _ hp
  | succ n hin ih =>
    obtain ⟨x,hx,hm⟩ := ih
    have hri := T.pos i
    have hr := T.mono hin
    obtain ⟨y,hy,he⟩ := T.lift_integral n (T.r i).toNat (by omega) x hx
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ T.r i)] at he
    refine ⟨y, hy, ?_⟩
    intro h
    have hm' := (T.ge_shift n p y (T.r i) hr ((T.D (n+1)).ge_mono hy (by omega))).mp h
    have hh := T.ge_act n p he
    rw [map_sub] at hh
    have hk := (T.D n).ge_sub hh he
    rw [sub_sub_sub_comm] at hk
    exact hm ((ge_congr hk).mp hm')

end K937.Tower

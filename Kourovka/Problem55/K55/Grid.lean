import K55.Fan

/-! Evaluation of the original three terms on a finite grid. A zero
vector has no finite weight, so it is excluded from the active set. -/
set_option autoImplicit false
namespace K55

section Grid
variable {J : Type*}

/-- If location i is nonzero, some other nonzero summand has no greater
weight. This is the consequence of a three-term relation over a valued field. -/
def ThreeTerms (a b c : Prop) (x y z : ℚ) : Prop :=
  (a → (b ∧ y ≤ x) ∨ (c ∧ z ≤ x)) ∧
  (b → (a ∧ x ≤ y) ∨ (c ∧ z ≤ y)) ∧
  (c → (a ∧ x ≤ z) ∨ (b ∧ y ≤ z))

/-- The adjusted weight has a least finite value. Evaluating the three
terms with this value at each possible location rules out a unique minimum. -/
theorem fan_of_grid (X Y : J → J) (hX : Function.Surjective X) (hY : Function.Surjective Y)
    (a : J → Prop) (w : J → ℚ) (x y : ℚ)
    (hmin : ∃ p, a p ∧ ∀ u, a u → w p ≤ w u)
    (h : ∀ u, ThreeTerms (a u) (a (X u)) (a (Y u)) (w u) (w (X u) + x) (w (Y u) + y)) :
    OnFan (x,y) := by
  obtain ⟨p,hp,hm⟩ := hmin
  apply fan_min
  · rintro ⟨hx,hy⟩
    rcases (h p).1 hp with ⟨ha,hw⟩ | ⟨ha,hw⟩
    · linarith [hm _ ha]
    · linarith [hm _ ha]
  · rintro ⟨hx,hxy⟩
    obtain ⟨z,hz⟩ := hX p
    have h₁ := (h z).2.1
    rw [hz] at h₁
    rcases h₁ hp with ⟨ha,hw⟩ | ⟨ha,hw⟩
    · linarith [hm _ ha]
    · linarith [hm _ ha]
  · rintro ⟨hy,hyx⟩
    obtain ⟨z,hz⟩ := hY p
    have h₂ := (h z).2.2
    rw [hz] at h₂
    rcases h₂ hp with ⟨ha,hw⟩ | ⟨ha,hw⟩
    · linarith [hm _ ha]
    · linarith [hm _ ha]

theorem grid_min {a : J → Prop} {w : J → ℚ} (ha : ∃ p, a p)
    (hfin : (w '' {p | a p}).Finite) :
    ∃ p, a p ∧ ∀ u, a u → w p ≤ w u := by
  have hne : (w '' {p | a p}).Nonempty := by
    obtain ⟨p,hp⟩ := ha
    exact ⟨w p,p,hp,rfl⟩
  obtain ⟨_,⟨p,hp,rfl⟩,hmin⟩ := Set.exists_min_image _ id hfin hne
  exact ⟨p,hp,fun u hu => hmin (w u) ⟨u,hu,rfl⟩⟩

theorem threeTerms_adjust {a b c : Prop} {u v w t x y : ℚ}
    (h : ThreeTerms a b c u v w) :
    ThreeTerms a b c (u - t) (v - (t+x) + x) (w - (t+y) + y) := by
  rw [show v - (t+x) + x = v - t by ring, show w - (t+y) + y = w - t by ring]
  simpa only [ThreeTerms, sub_le_sub_iff_right] using h
end Grid

namespace Grid

def pair (v : Plane) (h : ℤ × ℤ) : ℚ := v.1 * h.1 + v.2 * h.2

theorem pair_add (v : Plane) (a b : ℤ × ℤ) : pair v (a+b) = pair v a + pair v b := by
  simp [pair]
  ring

theorem rotating_pair (v : Plane) (n : ℕ) (p : ℤ × ℤ) :
    pair v ((fun h : ℤ × ℤ => (2*h.1+h.2,h.1+h.2))^[n] p) = pair (rotate n v) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    change pair _ _ = pair (rot^[n+1] v) p
    rw [Function.iterate_succ_apply']
    change pair (rot^[n] v) _ = _
    simp only [pair, rot, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring

/-- Finitely many weights modulo translation by the m-mesh suffice. -/
theorem periodic_min {m : ℤ} (hm : 0 < m) (a : ℤ × ℤ → Prop) (w : ℤ × ℤ → ℚ)
    (ha : ∃ p, a p)
    (hp : ∀ i j s t : ℤ, a (i,j) →
      w (i + m*s,j + m*t) = w (i,j)) :
    ∃ p, a p ∧ ∀ u, a u → w p ≤ w u := by
  apply grid_min ha
  have hfinite := ((Set.finite_Ico (0 : ℤ) m).prod (Set.finite_Ico (0 : ℤ) m)).image w
  apply hfinite.subset
  rintro _ ⟨⟨i,j⟩,hij,rfl⟩
  refine ⟨(i % m, j % m), ⟨⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,
    ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩⟩, ?_⟩
  have eq (x : ℤ) : x + m * (-(x / m)) = x % m := by
    rw [mul_neg, ← sub_eq_add_neg, ← Int.emod_def]
  simpa only [eq] using hp i j (-(i/m)) (-(j/m)) hij

/-- A single local weight, already evaluated on the array. -/
structure Array (m : ℤ) (v : Plane) (x y : ℤ × ℤ) where
  active : ℤ × ℤ → Prop
  weight : ℤ × ℤ → ℚ
  nonzero : ∃ i, active i
  translates : ∀ i j s t : ℤ, active (i,j) →
    weight (i + m*s,j + m*t) = weight (i,j) + pair v (s,t)
  triangle : ∀ p, ThreeTerms (active p) (active (p+x)) (active (p+y))
    (weight p) (weight (p+x)) (weight (p+y))

theorem array_fan {m : ℤ} (hm : 0 < m) {v : Plane} {x y : ℤ × ℤ}
    (A : Array m v x y) : OnFan (pair v x, pair v y) := by
  let w (p : ℤ × ℤ) := (m : ℚ) * A.weight p - pair v p
  have hp : ∀ i j s t : ℤ, A.active (i,j) → w (i + m*s,j + m*t) = w (i,j) := by
    intro i j s t h
    dsimp only [w]
    rw [A.translates i j s t h]
    simp [pair]
    ring
  apply fan_of_grid (· + x) (· + y) (fun z => ⟨z-x,sub_add_cancel _ _⟩)
    (fun z => ⟨z-y,sub_add_cancel _ _⟩) A.active w _ _ (periodic_min hm _ _ A.nonzero hp)
  intro p
  have h' : (0 : ℚ) < m := by exact_mod_cast hm
  dsimp only [w]
  rw [pair_add, pair_add]
  apply threeTerms_adjust
  simpa only [ThreeTerms, mul_le_mul_iff_right₀ h'] using A.triangle p

end Grid
end K55

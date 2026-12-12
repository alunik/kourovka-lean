import K2148.JumpDistance

/-!
# A geodesic ray with a prescribed three-block period

The first step of each block lies in a coset. The remaining steps are
a left translate of a single geodesic to the chosen representative.
-/

namespace K2148.Cay.Jumps

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ} {c : G}

/-- Endpoint after n complete blocks. -/
def base (u : ℕ → G) (c : G) : ℕ → G
  | 0 => 1
  | n+1 => base u c n * u (n%3) * c

def period (u : ℕ → G) (c : G) : G := u 0*c*u 1*c*u 2*c

theorem base_period (u : ℕ → G) (c : G) (n : ℕ) :
    base u c (3*n) = period u c ^ n := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [Nat.mul_succ, base, base, base, ih,
      show (3*n+2)%3 = 2 by omega,
      show (3*n+1)%3 = 1 by omega,
      show (3*n)%3 = 0 by omega, pow_succ]
    simp only [period, mul_assoc]

theorem base_length (hc : Shortest Y H c) (hs : X.Shortcuts Y H) (hf : X.Forced Y H K)
    {u : ℕ → G} (hu : ∀ i < 3, u i ∈ H) (hb : ∀ i < 3, 2*K < X.d 1 (u i)) (n : ℕ) :
    Y.d 1 (base u c n) = (1+Y.d 1 c)*n ∧
      Y.Nearest 1 (QuotientGroup.mk (base u c n) : G ⧸ H) (base u c n) := by
  induction n with
  | zero =>
    simp only [base, Nat.mul_zero, Nearest, Y.self]
    exact ⟨True.intro, rfl, (Y.dist_zero.mpr rfl).symm⟩
  | succ n ih =>
    have hn : n%3 < 3 := by omega
    have h := hc.next hs hf (hu _ hn) (hb _ hn) ih.2
    rw [Nat.mul_succ, ← ih.1]
    exact h

/-- The infinite ray, using the quotient and remainder as the block
index and the position within the block. -/
def point (u : ℕ → G) (c : G) (q : ℕ → G) (L i : ℕ) : G :=
  if i%L = 0 then base u c (i/L)
  else base u c (i/L) * u (i/L%3) * q (i%L-1)

variable {L : ℕ} {q : ℕ → G}

theorem point_base (u : ℕ → G) (c : G) (q : ℕ → G) (hL : 0 < L) (n : ℕ) :
    point u c q L (L*n) = base u c n := by
  simp [point, Nat.mul_div_cancel_left n hL]

theorem point_after (u : ℕ → G) (hc : q (L-1) = c) (n j : ℕ) (hj : j < L) :
    point u c q L (L*n+(j+1)) = base u c n * u (n%3) * q j := by
  have hL : 0 < L := by omega
  by_cases he : j+1 = L
  · rw [he, ← Nat.mul_succ, point_base u c q hL, base, show j = L-1 by omega, hc]
  · have hj' : j+1 < L := by omega
    rw [Nat.add_comm (L*n)]
    simp [point, Nat.add_mul_div_left _ _ hL, Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt hj']

theorem point_step (hs : X.Shortcuts Y H) {u : ℕ → G} (hu : ∀ i < 3, u i ∈ H)
    {threshold : ℕ} (hL : 0 < L) (hq : Y.Walk q (L-1))
    (h0 : q 0 = 1) (hc : q (L-1) = c)
    (hbound : ∀ j < L-1, X.d (q j) (q (j+1)) ≤ threshold) (i : ℕ) :
    let p := point u c q L
    Y.d (p i) (p (i+1)) ≤ 1 ∧
    (if i%L = 0 then X.d (p i) (p (i+1)) = X.d 1 (u (i/L%3)) ∧
      (QuotientGroup.mk (p i) : G ⧸ H) = QuotientGroup.mk (p (i+1))
    else X.d (p i) (p (i+1)) ≤ threshold) := by
  have hr := Nat.mod_lt i hL
  have hnext := point_after u hc (i/L) (i%L) hr
  rw [← Nat.add_assoc, Nat.div_add_mod] at hnext
  dsimp only
  rw [hnext]
  by_cases h : i%L = 0
  · have hstart : point u c q L i = base u c (i/L) := by simp [point, h]
    rw [ite_eq_left h, hstart, h, h0, mul_one]
    have he : (QuotientGroup.mk (base u c (i/L)) : G ⧸ H) =
        QuotientGroup.mk (base u c (i/L) * u (i/L%3)) := by
      apply QuotientGroup.eq.mpr
      simpa using hu (i/L%3) (by omega)
    exact ⟨(hs _ _).mpr (.inr he), by simpa using X.left (base u c (i/L)) 1 (u (i/L%3)), he⟩
  · have hprev : point u c q L i = base u c (i/L) * u (i/L%3) * q (i%L-1) :=
      by simp [point, h]
    rw [ite_eq_right h, hprev, Y.left, X.left]
    have hy := hq (i%L-1) (by omega)
    have hx := hbound (i%L-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hy hx
    exact ⟨hy,hx⟩

/-- The prescribed order repeats all along a ray. Stopping at the end
of the n-th period gives the desired geodesic for the n-th power. -/
theorem patterned (hs : X.Shortcuts Y H) (hf : X.Forced Y H K) (hc : Shortest Y H c)
    {u : ℕ → G} (hu : ∀ i < 3, u i ∈ H) {threshold : ℕ}
    (hlong : ∀ i < 3, threshold + 100*K < X.d 1 (u i))
    (hgap : ∀ i < 3, ∀ j < 3, i ≠ j →
      X.d 1 (u i) + 100*K < X.d 1 (u j) ∨ X.d 1 (u j) + 100*K < X.d 1 (u i))
    (hq : Y.Walk q (Y.d 1 c)) (h0 : q 0 = 1) (hend : q (Y.d 1 c) = c)
    (hbound : ∀ j < Y.d 1 c, X.d (q j) (q (j+1)) ≤ threshold) :
    Nonempty (X.JumpPattern Y H K (period u c)) := by
  let L := 1 + Y.d 1 c
  have hL : 0 < L := by unfold L; omega
  have hlen : L-1 = Y.d 1 c := by unfold L; omega
  let p := point u c q L
  have he (i : ℕ) := point_step (c := c) hs hu hL (show Y.Walk q (L-1) by rw [hlen]; exact hq)
    h0 (by rw [hlen]; exact hend)
    (show ∀ j < L-1, X.d (q j) (q (j+1)) ≤ threshold by rw [hlen]; exact hbound) i
  have hb : ∀ i < 3, 2*K < X.d 1 (u i) := by
    intro i hi
    have := hlong i hi
    omega
  refine ⟨⟨L, threshold, fun i => X.d 1 (u i), hL, hlong, hgap, ?_⟩⟩
  intro n
  have hp0 : p 0 = 1 := by simpa [p, base] using point_base u c q hL 0
  have hpn : p (3*L*n) = base u c (3*n) := by
    rw [show 3*L*n = L*(3*n) by rw [Nat.mul_comm 3 L, Nat.mul_assoc]]
    exact point_base u c q hL _
  refine ⟨p, ⟨fun i _ => (he i).1, ?_⟩, hp0, hpn.trans (base_period u c n), fun i _ => (he i).2⟩
  rw [hp0, hpn, (base_length hc hs hf hu hb (3*n)).1]
  change L * (3*n) = 3*L*n
  rw [Nat.mul_comm 3 L, Nat.mul_assoc]

end K2148.Cay.Jumps

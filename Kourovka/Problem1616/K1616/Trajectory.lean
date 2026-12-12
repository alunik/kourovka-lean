import K1616.Defs

/-!
The commutator trajectory for the product of the two elementary matrices.
The scaling map records degrees in a central indeterminate. No commutativity
or cancellation is required of the coefficient ring.
-/

noncomputable section
namespace K1616
namespace Trajectory

variable {G S : Type} [Group G] [Ring S]
abbrev M (S : Type) := Matrix (Fin 3) (Fin 3) S

/-- Record an upper bound on degree and the coefficient at that bound.
The recorded coefficient is allowed to vanish. -/
def Term (σ : S →+* Polynomial S) (d : ℕ) (p a : S) : Prop :=
  (σ p).natDegree ≤ d ∧ (σ p).coeff d = a

variable {σ : S →+* Polynomial S} {m n : ℕ} {p q a b : S}

lemma Term.add (hp : Term σ n p a) (hq : Term σ n q b) : Term σ n (p + q) (a + b) := by
  unfold Term
  rw [map_add, Polynomial.coeff_add, hp.2, hq.2]
  exact ⟨Polynomial.natDegree_add_le_of_degree_le hp.1 hq.1, rfl⟩

lemma Term.neg (hp : Term σ n p a) : Term σ n (-p) (-a) := by
  unfold Term
  rw [map_neg, Polynomial.coeff_neg, hp.2]
  exact ⟨Polynomial.natDegree_neg_le_of_le hp.1, rfl⟩

lemma Term.mul (hp : Term σ m p a) (hq : Term σ n q b) : Term σ (m+n) (p*q) (a*b) := by
  unfold Term
  rw [map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]
  exact ⟨Polynomial.natDegree_mul_le_of_le hp.1 hq.1, rfl⟩

lemma term_one_degree (hp : σ p = Polynomial.monomial 1 p) : Term σ 1 p p := by
  unfold Term
  rw [hp]
  exact ⟨Polynomial.natDegree_monomial_le _, Polynomial.coeff_monomial_same _ _⟩

def Top (σ : S →+* Polynomial S) (d : ℕ) (P A : M S) : Prop :=
  ∀ i j, Term σ d (P i j) (A i j)

def Signed (σ : S →+* Polynomial S) (d : ℕ) (P A : M S) : Prop :=
  Top σ d P A ∨ Top σ d P (-A)

variable {P Q A D : M S}

lemma Top.mul (hp : Top σ m P A) (hq : Top σ n Q D) : Top σ (m+n) (P*Q) (A*D) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hp i 0).mul (hq 0 j)).add ((hp i 1).mul (hq 1 j))).add ((hp i 2).mul (hq 2 j))

lemma Signed.mul (hp : Signed σ m P A) (hq : Signed σ n Q D) :
    Signed σ (m+n) (P*Q) (A*D) := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (hp.mul hq)
  · exact Or.inr (by simpa only [mul_neg] using hp.mul hq)
  · exact Or.inr (by simpa only [neg_mul] using hp.mul hq)
  · exact Or.inl (by simpa only [neg_mul_neg] using hp.mul hq)

def upper (S : Type) [Ring S] : M S := !![1,1,0; 0,1,1; 0,0,1]
def back (S : Type) [Ring S] : M S := !![1,-1,1; 0,1,-1; 0,0,1]
def initial (x y : S) : M S := !![1,0,0; x,1,0; x+y,0,1]
def initialInv (x y : S) : M S := !![1,0,0; -x,1,0; -(x+y),0,1]
def column (x y t : S) : M S := !![0,0,0; x*t,0,0; (x+y)*t,0,0]

lemma upper_back : upper S * back S = 1 := by
  simp [upper, back, Matrix.one_fin_three]

lemma initial_inverse (x y : S) : initial x y * initialInv x y = 1 := by
  simp [initial, initialInv, Matrix.one_fin_three]

lemma column_upper (x y a b : S) :
    column x y a * upper S * column x y b = column x y (a*x*b) := by
  rw [mul_assoc]
  simp only [column, upper, Matrix.mul_fin_three]
  simp [mul_assoc]

lemma column_back (x y a b : S) :
    column x y a * back S * column x y b = column x y (a*y*b) := by
  rw [mul_assoc]
  simp only [column, back, Matrix.mul_fin_three]
  simp [add_mul, mul_assoc]

lemma upper_top (σ : S →+* Polynomial S) : Signed σ 0 (upper S) (upper S) := by
  left
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper, Term]

lemma back_top (σ : S →+* Polynomial S) : Signed σ 0 (back S) (back S) := by
  left
  intro i j
  fin_cases i <;> fin_cases j <;> simp [back, Term]

lemma initial_top {x y : S} (hx : σ x = Polynomial.monomial 1 x)
    (hy : σ y = Polynomial.monomial 1 y) :
    Signed σ 1 (initial x y) (column x y 1) ∧
    Signed σ 1 (initialInv x y) (column x y 1) := by
  have h0 : Term σ 1 0 0 := by simp [Term]
  have h1 : Term σ 1 1 0 := by simp [Term, Polynomial.coeff_one]
  have tx := term_one_degree hx
  have txy := tx.add (term_one_degree hy)
  have hc : column x y 1 = !![0,0,0; x,0,0; x+y,0,0] := by simp [column]
  rw [hc]
  constructor
  · left
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact h0 | exact h1 | exact tx | exact txy
  · right
    intro i j
    fin_cases i <;> fin_cases j <;> simp [initialInv] <;>
      first | exact h0 | exact h1 | exact tx.neg | simpa using txy.neg

/-- Conjugating the iterate by a power of h allows both the forward and
inverse trajectories to be computed using the preceding pair. -/
def z (g h : G) (n : ℕ) : G := h^n * (h⁻¹ * iter g h n) * (h^n)⁻¹

lemma z_zero (g h : G) : z g h 0 = h⁻¹ * g := by simp [z, iter]

lemma z_succ (g h : G) (n : ℕ) : z g h (n+1) = (z g h n)⁻¹ * h⁻¹ * z g h n := by
  simp only [z, iter, pow_succ, mul_inv_rev, inv_inv]
  group

lemma z_succ_inv (g h : G) (n : ℕ) : (z g h (n+1))⁻¹ = (z g h n)⁻¹ * h * z g h n := by
  rw [z_succ]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

lemma z_stops {g h : G} (hn : iter g h n = 1) : z g h n = h⁻¹ := by
  rw [z, hn]
  group

lemma image_inv (ρ : G →* M S) (a : G) {B : M S} (hm : ρ a * B = 1) :
    ρ a⁻¹ = B := by
  apply left_inv_eq_right_inv _ hm
  rw [← map_mul, inv_mul_cancel, map_one]

def word (x y : S) (n : ℕ) (c : Bool) : S :=
  FreeMonoid.lift (fun c : Bool => if c then y else x) (foldW n c)

lemma word_zero (x y : S) (c : Bool) : word x y 0 c = 1 := by
  simp [word, foldW]

lemma word_succ (x y : S) (n : ℕ) (c : Bool) :
    word x y (n+1) c = word x y n false * (if c then y else x) * word x y n true := by
  simp only [word, foldW, map_mul, FreeMonoid.lift_eval_of]

lemma z_profiles (ρ : G →* M S) (g h : G) (x y : S) (σ : S →+* Polynomial S)
    (hx : σ x = Polynomial.monomial 1 x) (hy : σ y = Polynomial.monomial 1 y)
    (hh : ρ h = upper S) (hhi : ρ h⁻¹ = back S) (hg : ρ g = ρ h * initial x y)
    (n : ℕ) :
    Signed σ (2^n) (ρ (z g h n)) (column x y (word x y n true)) ∧
    Signed σ (2^n) (ρ (z g h n)⁻¹) (column x y (word x y n false)) := by
  induction n with
  | zero =>
    have hz : ρ (z g h 0) = initial x y := by
      rw [z_zero, map_mul, hg, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hzi : ρ (z g h 0)⁻¹ = initialInv x y :=
      image_inv ρ _ (by rw [hz, initial_inverse])
    rw [hz, hzi, word_zero, word_zero, pow_zero]
    exact initial_top hx hy
  | succ n ih =>
    have hp := (ih.2.mul (back_top σ)).mul ih.1
    have hq := (ih.2.mul (upper_top σ)).mul ih.1
    rw [column_back] at hp
    rw [column_upper] at hq
    constructor
    · rw [z_succ, map_mul, map_mul, hhi, word_succ, pow_succ, Nat.mul_two]
      exact hp
    · rw [z_succ_inv, map_mul, map_mul, hh, word_succ, pow_succ, Nat.mul_two]
      exact hq

lemma signed_ne_back {x y w : S} (h : Signed σ n P (column x y w))
    (hw : x*w ≠ 0) : P ≠ back S := by
  intro he
  subst P
  rcases h with h | h
  · have hc := (h 1 0).2
    change (σ 0).coeff n = x*w at hc
    exact hw (by simpa only [map_zero, Polynomial.coeff_zero] using hc.symm)
  · have hc := (h 1 0).2
    change (σ 0).coeff n = -(x*w) at hc
    exact hw (by simpa only [map_zero, Polynomial.coeff_zero, neg_eq_zero] using hc.symm)

end Trajectory

open Trajectory in
theorem trajectory {G S : Type} [Group G] [Ring S]
    (ρ : G →* Matrix (Fin 3) (Fin 3) S) (g h : G) (x y : S) (σ : S →+* Polynomial S)
    (hx : σ x = Polynomial.monomial 1 x) (hy : σ y = Polynomial.monomial 1 y)
    (hw : ∀ n, x * FreeMonoid.lift (fun c : Bool => if c then y else x) (foldW n true) ≠ 0)
    (hh : ρ h = !![1,1,0; 0,1,1; 0,0,1])
    (hg : ρ g = ρ h * !![1,0,0; x,1,0; x+y,0,1]) : ¬ LeftEngel h := by
  intro he
  obtain ⟨n, hn⟩ := he g
  have hhi : ρ h⁻¹ = back S := image_inv ρ h (by rw [hh]; exact upper_back)
  have hp := (z_profiles ρ g h x y σ hx hy hh hhi hg n).1
  apply signed_ne_back hp (hw n)
  rw [z_stops hn, hhi]

end K1616

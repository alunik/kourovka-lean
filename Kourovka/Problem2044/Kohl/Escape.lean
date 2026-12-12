import Kohl.Val

namespace Kohl
open Tag

private theorem link {p q : Node} (h : Edge p q) : Conn p q := .rel _ _ h
private theorem rev {p q : Node} (h : Conn p q) : Conn q p := .symm _ _ h
private theorem glue {p q r : Node} (h : Conn p q) (g : Conn q r) : Conn p r :=
  .trans _ _ _ h g

/-- The possible destinations, with a bound on the coordinate of a surviving power. -/
private def Reaches (p : Node) (M : ℕ) : Prop :=
  (∃ t : Tag, Conn p (t,0)) ∨ Conn p (S,-1) ∨
    (∃ (e : Bool) (k : ℕ), (5:ℕ)^k ≤ M ∧ Conn p (A e,(5:ℤ)^k))

private theorem via {p q : Node} {M : ℕ} (h : Conn p q) (g : Reaches q M) :
    Reaches p M := by
  rcases g with ⟨t,ht⟩ | hm | ⟨e,k,hle,hk⟩
  · exact .inl ⟨t, glue h ht⟩
  · exact .inr (.inl (glue h hm))
  · exact .inr (.inr ⟨e,k,hle,glue h hk⟩)

/-- Floor division by two contracts the interval [-n-1,n] for n positive. -/
private theorem sinkAux (M n : ℕ) (x : ℤ) (hl : -(n:ℤ)-1 ≤ x) (hu : x ≤ n) :
    Reaches (S,x) M := by
  induction n generalizing x with
  | zero =>
    rcases (show x = 0 ∨ x = -1 by omega) with rfl | rfl
    · exact .inl ⟨S,.refl _⟩
    · exact .inr (.inl (.refl _))
  | succ n ih =>
    have h : Conn (S,x/2) (S,x) := by
      rcases (show 2*(x/2) = x ∨ 2*(x/2)+1 = x by omega) with h | h
      · have g := link (Edge.sink0 (x/2))
        rw [h] at g
        exact g
      · have g := link (Edge.sink1 (x/2))
        rw [h] at g
        exact g
    exact via (rev h) (ih (x/2) (by omega) (by omega))

private theorem sink (M : ℕ) (x : ℤ) : Reaches (S,x) M :=
  sinkAux M x.natAbs x (by omega) (by omega)

/-- Perform a whole run of identical factor replacements in A or C. -/
private theorem transfer (X : Tag) (a b : ℤ)
    (step : ∀ u : ℤ, Conn (X,a*u) (X,b*u)) (k : ℕ) (u : ℤ) :
    Conn (X,a^k*u) (X,b^k*u) := by
  induction k generalizing u with
  | zero => simp only [pow_zero,one_mul]; exact .refl _
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    refine glue (step (a^k*u)) ?_
    simpa only [mul_assoc,mul_left_comm,mul_comm] using ih (b*u)

/-- Bit after k steps, each of which toggles it. -/
private def twist : ℕ → Bool → Bool
  | 0, e => e
  | k+1, e => twist k (!e)

private theorem twistNot (k : ℕ) (e : Bool) : twist k (!e) = !(twist k e) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => exact ih (!e)

private theorem transferB (k : ℕ) (e : Bool) (u : ℤ) :
    Conn (B e,2^k*u) (B (twist k e),5^k*u) := by
  induction k generalizing e u with
  | zero => simp only [pow_zero,one_mul,twist]; exact .refl _
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    refine glue (link (Edge.bm e (2^k*u))) ?_
    simpa only [twist,mul_assoc,mul_left_comm,mul_comm] using ih (!e) (5*u)

private theorem oddFive (k : ℕ) (u : ℤ) (hu : ¬ 2 ∣ u) : ¬ 2 ∣ 5^k*u := by
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [pow_succ',mul_assoc]; omega

private theorem noThreeFive (k : ℕ) (u : ℤ) (hu : ¬ 3 ∣ u) : ¬ 3 ∣ 5^k*u := by
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [pow_succ',mul_assoc]; omega

private theorem noFiveThree (k : ℕ) (u : ℤ) (hu : ¬ 5 ∣ u) : ¬ 5 ∣ 3^k*u := by
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [pow_succ',mul_assoc]; omega

private theorem noFiveTwo (k : ℕ) (u : ℤ) (hu : ¬ 5 ∣ u) : ¬ 5 ∣ 2^k*u := by
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [pow_succ',mul_assoc]; omega

private theorem activeFive (k : ℕ) (hk : 0 < k) (t : ℤ) (h2 : ¬ 2 ∣ t)
    (h3 : ¬ 3 ∣ t) : Active (5^k*t) := by
  refine ⟨oddFive k t h2, ?_, noThreeFive k t h3⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact ⟨5^m*t,by rw [pow_succ',mul_assoc]⟩

/-- The intermediate 3-power makes it possible to double k without changing t. -/
private theorem advance (k : ℕ) (e : Bool) (t : ℤ) (h3 : ¬ 3 ∣ t)
    (h5 : ¬ 5 ∣ t) : Conn (A e,5^k*t) (A (!e),5^(2*k)*t) := by
  refine glue (transfer (A e) 5 3 (fun u => link (Edge.am e u)) k t) ?_
  refine glue (link (Edge.ac e _ (noFiveThree k t h5))) ?_
  refine glue ?_ (link (Edge.ca (!e) _ (noThreeFive (2*k) t h3)))
  rw [pow_mul,show (5:ℤ)^2 = 25 by decide]
  exact transfer (C (!e)) 3 25 (fun u => link (Edge.cm (!e) u)) k t

private theorem advanceMany (k n : ℕ) (e : Bool) (t : ℤ) (h3 : ¬ 3 ∣ t)
    (h5 : ¬ 5 ∣ t) : ∃ f : Bool, Conn (A e,5^k*t) (A f,5^(2^n*k)*t) := by
  induction n with
  | zero => simp only [pow_zero,one_mul]; exact ⟨e,.refl _⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨!f, ?_⟩
    rw [pow_succ',mul_assoc]
    exact glue hf (advance _ f t h3 h5)

/-- Both 3 to 5 and 3 to 25 transfers have cubic cost. -/
private theorem cubic (c : ℤ) (hc : c.natAbs ≤ 27) (k : ℕ) (u : ℤ) :
    (c^k*u).natAbs ≤ (((3:ℤ)^k*u).natAbs+1)^3 := by
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.le_succ _) 3)
  rw [mul_pow]
  refine Nat.mul_le_mul ?_ (Nat.le_self_pow (by decide) _)
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hc k

private theorem bBound (k : ℕ) (u : ℤ) :
    ((2:ℤ)^k*u+1).natAbs ≤ (((5:ℤ)^k*u).natAbs+1)^3 := by
  refine le_trans (Int.natAbs_add_le _ _) ?_
  refine le_trans ?_ (Nat.le_self_pow (by decide) _)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)) (by decide)

/-- A true bit at the odd end of the test forces a sink path. -/
private theorem failTest (M : ℕ) (e : Bool) (x : ℤ) (ha : Active x)
    (bad : twist (vtwo (x-1)) e = true) : Reaches (A e,x) M := by
  have hv := ha.2.1
  obtain ⟨u,hu,hx⟩ := decomp (x-1) (by omega)
  refine via (link (Edge.test e x ha)) ?_
  have path := transferB (vtwo (x-1)) e u
  rw [bad,←hx] at path
  exact via path (via (link (Edge.oddB _ (oddFive _ _ hu))) (sink _ _))

/-- Once the valuation is constant, one of two consecutive tests must fail. -/
private theorem cofactor (M : ℕ) (e : Bool) (k : ℕ) (hk : 0 < k) (t : ℤ)
    (ht : t ≠ 1) (h2 : ¬ 2 ∣ t) (h3 : ¬ 3 ∣ t) (h5 : ¬ 5 ∣ t) :
    Reaches (A e,5^k*t) M := by
  let n := vtwo (t-1)
  obtain ⟨f,hf⟩ := advanceMany k n e t h3 h5
  refine via hf ?_
  cases hb : twist n f with
  | true =>
    refine failTest M f _ (activeFive _ (Nat.mul_pos (Nat.two_pow_pos n) hk) t h2 h3) ?_
    rw [settles t ht k hk n le_rfl]
    exact hb
  | false =>
    refine via (advance (2^n*k) f t h3 h5) ?_
    rw [←mul_assoc 2 (2^n) k,←pow_succ' 2 n]
    refine failTest M (!f) _ (activeFive _ (Nat.mul_pos (Nat.two_pow_pos (n+1)) hk) t h2 h3) ?_
    rw [settles t ht k hk (n+1) (Nat.le_succ n), twistNot]
    change (!(twist n f)) = true
    exact congrArg Bool.not hb

private theorem finishA (M : ℕ) (e : Bool) (x : ℤ) (h3 : ¬ 3 ∣ x)
    (hle : x.natAbs ≤ M) : Reaches (A e,x) M := by
  by_cases ha : Active x
  · obtain ⟨k,t,h5,rfl⟩ := split_prime 5 (by decide) x (by omega)
    by_cases ht : t = 1
    · subst t
      rw [mul_one,Int.natAbs_pow] at hle
      rw [mul_one]
      exact .inr (.inr ⟨e,k,hle,.refl _⟩)
    have hk : 0 < k := by
      by_contra h
      have h0 : k = 0 := by omega
      have hd := ha.2.1
      rw [h0,pow_zero,one_mul] at hd
      exact h5 hd
    exact cofactor M e k hk t ht (fun h => ha.1 (dvd_mul_of_dvd_right h _))
      (fun h => h3 (dvd_mul_of_dvd_right h _)) h5
  · exact via (link (Edge.badA e x h3 ha)) (sink M x)

private theorem twistTwice (k : ℕ) (e : Bool) : twist k (twist k e) = e := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    change twist k (!(twist k (!e))) = e
    rw [twistNot,ih,Bool.not_not]

/-- Every nonzero test coordinate can be taken backwards to its 5-free end. -/
private theorem fromB (e : Bool) (x : ℤ) (hx : x ≠ 0) :
    Reaches (B e,x) ((x.natAbs+1)^3) := by
  obtain ⟨a,u,hu,rfl⟩ := split_prime 5 (by decide) x hx
  have path := transferB a (twist a e) u
  rw [twistTwice] at path
  refine via (rev path) ?_
  by_cases h : Active (2^a*u+1)
  · have htest := link (Edge.test (twist a e) _ h)
    rw [add_sub_cancel_right] at htest
    exact via (rev htest) (finishA _ _ _ h.2.2 (bBound a u))
  · exact via (link (Edge.badB _ _ (noFiveTwo a u hu) h)) (sink _ _)

/-- Each component reaches a fixed exceptional vertex or a power of 5 of
polynomially bounded size, including when the starting coordinate is negative. -/
theorem escape (p : Node) :
    (∃ t : Tag, Conn p (t,0)) ∨ Conn p (S,-1) ∨
    (∃ (e : Bool) (k : ℕ), (5:ℕ)^k ≤ (p.2.natAbs + 1)^3 ∧ Conn p (A e,(5:ℤ)^k)) := by
  obtain ⟨t,x⟩ := p
  change Reaches (t,x) ((x.natAbs+1)^3)
  by_cases hx : x = 0
  · subst x
    exact .inl ⟨t,.refl _⟩
  cases t with
  | S => exact sink _ _
  | B e => exact fromB e x hx
  | A e =>
    obtain ⟨a,u,hu,rfl⟩ := split_prime 3 (by decide) x hx
    refine via (rev (transfer (A e) 5 3 (fun v => link (Edge.am e v)) a u)) ?_
    exact finishA _ e _ (noThreeFive a u hu) (cubic 5 (by decide) a u)
  | C e =>
    obtain ⟨a,u,hu,rfl⟩ := split_prime 3 (by decide) x hx
    refine via (transfer (C e) 3 25 (fun v => link (Edge.cm e v)) a u) ?_
    have h3 := noThreeFive (2*a) u hu
    rw [pow_mul,show (5:ℤ)^2 = 25 by decide] at h3
    exact via (link (Edge.ca e _ h3)) (finishA _ e _ h3 (cubic 25 (by decide) a u))

end Kohl

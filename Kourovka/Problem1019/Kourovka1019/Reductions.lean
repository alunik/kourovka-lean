import Kourovka1019.Main

/-! Descent on nonzero right multiples and the odd-order reduction. -/
set_option autoImplicit false
universe u
namespace Levchuk
variable {R : Type u} [NonUnitalRing R]

def Falls (t s : R) : Prop := t ≠ 0 ∧ ∃ r, t = s * r

theorem finiteDescent [Finite R] (h : Radical R) : WellFounded (Falls (R := R)) := by
  let : IsTrans R Falls :=
    ⟨by
      rintro a b c ⟨hn, r, hr⟩ ⟨_, s, hs⟩
      exact ⟨hn, s * r, by rw [hr, hs, mul_assoc]⟩⟩
  let : Std.Irrefl (α := R) Falls :=
    ⟨by
      rintro a ⟨hn, r, hr⟩
      obtain ⟨s, hs, _⟩ := h (-r)
      have k : circ a (-r) = -r := by
        unfold circ
        rw [mul_neg, ← hr]
        abel
      apply hn
      calc
        a = circ (circ a (-r)) s := by rw [ca, hs, circ_zero]
        _ = 0 := by rw [k, hs]⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem cancelIn (h : Radical R) {I : Set R} (n : CircleNormal I)
    {a b : R} (hb : b ∈ I) (hab : circ a b ∈ I) : a ∈ I := by
  obtain ⟨w, hw, _⟩ := h b
  have g := n.2.1 _ hab _ (n.2.2.1 _ hb _ hw)
  rwa [ca, hw, circ_zero] at g

theorem descend (h : Radical R) (wf : WellFounded (Falls (R := R)))
    {I J : Set R} (li : LieSet I) (lj : LieSet J)
    (ni : CircleNormal I) (nj : CircleNormal J)
    (ns : CircleNormal (plusSet I J)) : plusSet I J ⊆ prodSet J I := by
  have np := prodNormal h nj ni
  intro s
  induction s using wf.induction with
  | h s ih =>
    intro hs
    obtain ⟨i, hi, j, hj, he⟩ := (show ∃ i ∈ I, ∃ j ∈ J, s = i+j from hs)
    obtain ⟨w, hw, _⟩ := h i
    have hwi := ni.2.2.1 i hi w hw
    have hj' := lj.2.1 j hj
    have h₁ : -j ∈ prodSet J I := ⟨-j, hj', 0, li.1, by simp⟩
    have h₂ : w ∈ prodSet J I := ⟨0, lj.1, w, hwi, by simp⟩
    apply cancelIn h np h₁
    apply cancelIn h np h₂
    by_cases e : circ (circ s (-j)) w = 0
    · rw [e]; exact np.1
    have k : circ s (-j) = i - s*j := by
      simp only [circ, mul_neg, he]
      abel
    apply ih _ ⟨e, -j - j*w, ?_⟩
    · exact ns.2.1 _ (ns.2.1 s hs (-j) ⟨0, li.1, -j, hj', by simp⟩)
        w ⟨w, hwi, 0, lj.1, by simp⟩
    · rw [k]
      calc
        circ (i - s*j) w = circ i w + s * (-j - j*w) := by
          simp only [circ, sub_mul, mul_sub, mul_neg, mul_assoc]
          abel
        _ = _ := by rw [hw, zero_add]

theorem criterion_of_descent (h : Radical R) (wf : WellFounded (Falls (R := R))) :
    Agreement R ↔ Principal R ∧ Mixed R := by
  refine ⟨fun e => ⟨principalOf h e, mixedOf e⟩, ?_⟩
  rintro ⟨p, b⟩
  apply (criterion h).mpr
  refine ⟨p, b, ?_⟩
  intro x y
  apply liftOfProduct h p
  exact descend h wf (dLie x) (dLie y) (lieToNormal p b (dLie x))
    (lieToNormal p b (dLie y)) (lieToNormal p b (plusLie (dLie x) (dLie y)))
    ⟨x, memD x, y, memD y, rfl⟩

theorem finite_criterion [Finite R] (h : Radical R) :
    Agreement R ↔ Principal R ∧ Mixed R :=
  criterion_of_descent h (finiteDescent h)

theorem squareD (p : Principal R) (t : R) : t*t ∈ D t := by
  have n : CircleNormal (D t : Set R) := by rw [← p t]; exact cNormal t
  have k := (D t).sub_mem (n.2.1 _ (memD t) _ (memD t)) ((D t).add_mem (memD t) (memD t))
  rwa [show circ t t - (t+t) = t*t by unfold circ; abel] at k

theorem oddMixed (o : Odd (Nat.card R)) (p : Principal R) : Mixed R := by
  obtain ⟨k, hk⟩ := o
  intro x y
  have l := plusLie (dLie x) (dLie y)
  let H : AddSubgroup R :=
    { carrier := plusSet (D x : Set R) (D y : Set R)
      zero_mem' := l.1
      neg_mem' := fun {_} ht => l.2.1 _ ht
      add_mem' := fun {_ _} ht hu => l.2.2.1 _ ht _ hu }
  have a : x*x ∈ H := ⟨_, squareD p x, 0, (D y).zero_mem, by simp⟩
  have b : y*y ∈ H := ⟨0, (D x).zero_mem, _, squareD p y, by simp⟩
  have c : (x+y)*(x+y) ∈ H :=
    dLeast l ⟨x, memD x, y, memD y, rfl⟩ (squareD p (x+y))
  have d : bracket x y ∈ H :=
    l.2.2.2 x ⟨x, memD x, 0, (D y).zero_mem, by simp⟩ y
  have two : (2 : ℕ) • (x*y) ∈ H := by
    have g := H.add_mem (H.sub_mem (H.sub_mem c a) b) d
    rw [show (x+y)*(x+y) - x*x - y*y + bracket x y = (2 : ℕ) • (x*y) by
      simp only [bracket, add_mul, mul_add, two_nsmul]; abel] at g
    exact g
  have m := H.nsmul_mem two k
  have z : Nat.card R • (x*y) = 0 := card_nsmul_eq_zero'
  rw [hk, add_smul, one_smul, Nat.mul_comm 2 k, mul_smul] at z
  have e : x*y = -(k • (2 : ℕ) • (x*y)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact z
  change x*y ∈ H
  rw [e]
  exact H.neg_mem m

theorem finite_odd_criterion [Finite R] (h : Radical R) (o : Odd (Nat.card R)) :
    Agreement R ↔ Principal R :=
  ⟨principalOf h, fun p => (finite_criterion h).mpr ⟨p, oddMixed o p⟩⟩

end Levchuk

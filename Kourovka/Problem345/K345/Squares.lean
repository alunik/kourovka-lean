import K345.SquaresBounds
import K345.SquaresIter
import K345.Basic
import K345.Paths

namespace K345
open Matrix
namespace Squares

variable {n : ℕ} {S V : Subgroup (MU n)}
variable {i j t : Fin n} {a b : ℤ} {k d : ℕ} {x : MU n}

theorem chainLe (hc : Chain d S V) : S ≤ V := by
  induction hc with
  | zero => exact le_rfl
  | step _ h _ ih => exact h.trans ih

theorem Trail.evenPow (h : Trail (ev n) k i j a) : (2 : ℤ)^(k+1) ∣ a := by
  induction h with
  | @edge i j x hx hij =>
      simpa only [Nat.zero_add, pow_one, Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero]
        using ev_even hx i j
  | @cons k i t j x a hx hit _ ih =>
      rw [pow_succ']
      refine mul_dvd_mul ?_ ih
      simpa only [Matrix.sub_apply, Matrix.one_apply_ne hit.ne, sub_zero]
        using ev_even hx i t

theorem Trail.uncons (h : Trail S (k+1) i j a) :
    ∃ (m : Fin n) (s : MU n) (w : ℤ), s ∈ S ∧ i < m ∧ Trail S k m j w ∧
      a = s.val i m * w := by
  cases h with
  | cons hs him hr => exact ⟨_, _, _, hs, him, hr, rfl⟩

/-- k is the number of edges minus one. Each side of the sandwich
    gets a full inductive path. At defect zero we require three even edges. -/
def deep : ℕ → ℕ
  | 0 => 2
  | d+1 => deep d + deep d + 2

theorem trail_quarter (hc : Chain d S (ev n)) (h : Trail S k i j a) (hk : deep d ≤ k) :
    ∃ u : ℤ, a = 4*u ∧ ∀ r, r ≤ i → HasT S r j u := by
  induction d generalizing S k i j a with
  | zero =>
      cases hc with
      | zero =>
          have h8 : (2:ℤ)^3 ∣ a := dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ hk)) h.evenPow
          obtain ⟨v,hv⟩ := h8
          exact ⟨2*v, by rw [hv]; ring,
            fun _ hr => ev_T (lt_of_le_of_lt hr h.lt) _ (dvd_mul_right _ _)⟩
  | succ d ih =>
      cases hc with
      | step hp hSV hn =>
          rw [deep] at hk
          obtain ⟨t, u, v, hl, hm, he⟩ := h.split (p := deep d)
            (q := k - (deep d + 2) + 1) (by omega)
          obtain ⟨A,hA,hsA⟩ := ih hp (hl.mono hSV) le_rfl
          obtain ⟨m,s,w,hs,htm,hr,rfl⟩ := hm.uncons
          obtain ⟨B,hB,hsB⟩ := ih hp (hr.mono hSV) (by omega)
          have hw := (hsB m le_rfl).int_mul hr.lt 4
          rw [← hB] at hw
          refine ⟨A * s.val t m * w, ?_, ?_⟩
          · rw [he, hA]; ring
          intro r hr'
          exact sandwich hSV hn hs
            (ut_upper (ev_le_ut n (chainLe hp (hSV hs))))
            (lt_of_le_of_lt hr' hl.lt) htm hr.lt
            (fun r' hle => hsA r' (hle.trans hr')) hw

theorem coeff_quarter (hc : Chain d S (ev n)) (hij : i < j)
    (h : Coeff S (deep d) i j a) : ∃ u : ℤ, a = 4*u ∧ HasT S i j u := by
  induction h with
  | zero => exact ⟨0, by ring, hasT_zero S i j⟩
  | word hk ht =>
      obtain ⟨u,hu,hT⟩ := trail_quarter hc ht hk
      exact ⟨u,hu,hT i le_rfl⟩
  | add _ _ ih ih' =>
      obtain ⟨u,hu,hT⟩ := ih
      obtain ⟨v,hv,hT'⟩ := ih'
      exact ⟨u+v, by rw [hu,hv,mul_add], hT.add hT' hij⟩
  | neg _ ih =>
      obtain ⟨u,hu,hT⟩ := ih
      exact ⟨-u, by rw [hu,mul_neg], hT.neg hij⟩

def Good (S : Subgroup (MU n)) (X : Mat n) : Prop :=
  Strict X ∧ ∀ i j, i < j → HasT S i j (X i j)

variable {X Y : Mat n}

theorem good_zero (S : Subgroup (MU n)) : Good S 0 :=
  ⟨fun _ _ _ => rfl, fun i j _ => hasT_zero S i j⟩

theorem Good.add (hX : Good S X) (hY : Good S Y) : Good S (X+Y) := by
  constructor
  · intro i j hij
    rw [Matrix.add_apply, hX.1 i j hij, hY.1 i j hij, add_zero]
  · exact fun i j hij => (hX.2 i j hij).add (hY.2 i j hij) hij

theorem Good.neg (hX : Good S X) : Good S (-X) := by
  constructor
  · intro i j hij
    rw [Matrix.neg_apply, hX.1 i j hij, neg_zero]
  · exact fun i j hij => (hX.2 i j hij).neg hij

theorem Good.sub (hX : Good S X) (hY : Good S Y) : Good S (X-Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem Good.mul (hX : Good S X) (hY : Good S Y) : Good S (X*Y) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    rcases le_total t i with ht|ht
    · rw [hX.1 i t ht, zero_mul]
    · rw [hY.1 t j (hij.trans ht), mul_zero]
  · intro i j hij
    rw [Matrix.mul_apply]
    have step : ∀ t, HasT S i j (X i t * Y t j) := by
      intro t
      by_cases hit : i < t
      · by_cases htj : t < j
        · exact (hX.2 i t hit).mul (hY.2 t j htj) hit htj
        · rw [hY.1 t j (le_of_not_gt htj), mul_zero]
          exact hasT_zero S i j
      · rw [hX.1 i t (le_of_not_gt hit), zero_mul]
        exact hasT_zero S i j
    suffices ∀ u : Finset (Fin n), HasT S i j (∑ t ∈ u, X i t * Y t j) from this _
    intro u
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hasT_zero S i j
    | @insert t u ht ih => rw [Finset.sum_insert ht]; exact (step t).add ih hij

theorem root_of_four {Z : Mat n} (hZ : Good S Z)
    (he : x.val = 1 + ((Z+Z)+(Z+Z))) : ∃ y ∈ S, y^2 = x := by
  obtain ⟨Y,hY,hfix⟩ := solve_y_add_sq (Good S) (good_zero S)
    (fun h h' => Good.sub h h') (fun h h' => Good.mul h h') (fun h => h.1) hZ
  have h2 := hY.add hY
  obtain ⟨y,hy,heq⟩ := decompose h2.1 h2.2
  refine ⟨y, hy, Units.ext ?_⟩
  rw [pow_two, Units.val_mul, heq, he, ← hfix]
  noncomm_ring

theorem quarter_of_bound (hc : Chain d S (ev n)) (hx : Upper x)
    (h : Bound S (deep d) (x.val-1)) :
    ∃ Z : Mat n, Good S Z ∧ x.val = 1 + ((Z+Z)+(Z+Z)) := by
  let Z : Mat n := Matrix.of fun i j => (x.val-1) i j / 4
  have hz : ∀ i j, (x.val-1) i j = 4 * Z i j := by
    intro i j
    change (x.val-1) i j = 4 * ((x.val-1) i j / 4)
    by_cases hij : i < j
    · obtain ⟨u,hu,_⟩ := coeff_quarter hc hij (h i j)
      omega
    · rw [hx i j (le_of_not_gt hij)]
      norm_num
  refine ⟨Z, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have h' := hz i j
    rw [hx i j hij] at h'
    omega
  · intro i j hij
    obtain ⟨u,hu,hT⟩ := coeff_quarter hc hij (h i j)
    have he : Z i j = u := by have := hz i j; omega
    rw [he]
    exact hT
  · ext i j
    have h' := hz i j
    rw [Matrix.sub_apply] at h'
    simp only [Matrix.add_apply]
    omega

end Squares

theorem finite_deep (d : ℕ) : ∃ r : ℕ, ∀ (n : ℕ) (S : Subgroup (MU n)),
    Chain d S (ev n) → ∀ x ∈ S.lowerCentralSeries r, ∃ y ∈ S, y^2 = x := by
  refine ⟨Squares.deep d, ?_⟩
  intro n S hc x hx
  have hu : ∀ x ∈ S, Upper x := fun _ h => ut_upper (ev_le_ut n (Squares.chainLe hc h))
  have hx' : x ∈ S ∧ Squares.Bound S (Squares.deep d) (x.val-1) :=
    Squares.controlled_lcs hu _ hx
  obtain ⟨Z,hZ,he⟩ := Squares.quarter_of_bound hc (hu _ hx'.1) hx'.2
  exact Squares.root_of_four hZ he

end K345

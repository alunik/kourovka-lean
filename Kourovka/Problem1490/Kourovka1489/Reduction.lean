import Kourovka1489.Factors

/-! Reduction of the exact problem to a large-prime bound on the number of
wide factors. The order estimate is isolated here as a separate proposition.
It is not an axiom and no proof of that input is asserted by this module. -/

namespace Kourovka1489
universe u

/-- The assertion of Jaikin-Zapirain's order estimate, in the notation of the Notebook. -/
def PolynomialOrder : Prop :=
  ∀ a : ℕ, ∃ h : ℕ, ∀ (p n e : ℕ), p.Prime → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n + e) →
      Nat.card (ConjClasses G) = HallCount p n e a →
        2*n + e ≤ h * p^6

/-- It suffices to bound the number of wide factors when the prime is large
compared to the given abundance. The threshold is uniform over the groups. -/
def EventuallyFewWide : Prop :=
  ∀ a : ℕ, ∃ N p₀ : ℕ, ∀ (p n e : ℕ), p.Prime → p₀ ≤ p → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n + e) →
      Nat.card (ConjClasses G) = HallCount p n e a → (wide G p).card ≤ N

theorem hall_lt_pow_nine {p n e a h : ℕ} (hp : p.Prime) (he : e ≤ 1)
    (hord : 2*n+e ≤ h*p^6) (hlarge : h+1+a < p) :
    HallCount p n e a < p^9 := by
  have hp1 := hp.pos
  have hn : n ≤ h * p ^ 6 := by omega
  have hpe := Nat.pow_le_pow_right hp1 (show e ≤ 8 by omega)
  have hterm : a*(p^2-1)*(p-1) ≤ a*p^8 := by
    calc
      _ ≤ a*p^2*p := Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ = a * p^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hp1 (by decide))
  unfold HallCount
  calc
    _ ≤ h*p^6*p^2 + p^8 + a*p^8 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hn (Nat.sub_le _ _)) hpe) hterm
    _ = (h+1+a)*p^8 := by ring
    _ < p*p^8 := Nat.mul_lt_mul_of_pos_right hlarge (by positivity)
    _ = p^9 := by ring

theorem uniform_of_order_and_wide (order : PolynomialOrder.{u})
    (few : EventuallyFewWide.{u}) : UniformCoclass.{u} := by
  intro a
  obtain ⟨h, ho⟩ := order a
  obtain ⟨N,p₀,hw⟩ := few a
  let B := max p₀ (h+2+a)
  refine ⟨max (N*7) (h*B^6), ?_⟩
  intro p n e hp he G _ _ hg hk
  have hsize := ho p n e hp he G hg hk
  by_cases hb : B ≤ p
  · have hb₁ := (le_max_left p₀ (h+2+a)).trans hb
    have hb₂ := (le_max_right p₀ (h+2+a)).trans hb
    have hclass : Nat.card (ConjClasses G) < p^(8+1) := by
      rw [hk]
      exact hall_lt_pow_nine hp he hsize (by omega)
    have hi := width_le_of_classes_lt_pow G hp (IsPGroup.of_card hg) hclass
    have hm := coclass_bound_of_widths G hp hg (b := 7) (fun i _ => hi i)
      (hw p n e hp hb₁ he G hg hk)
    exact hm.trans (Nat.add_le_add_left (le_max_left _ _) _)
  · have hs := hsize.trans (Nat.mul_le_mul_left h
      (Nat.pow_le_pow_left (le_of_not_ge hb) 6))
    exact hs.trans ((le_max_right _ _).trans (Nat.le_add_left _ _))

theorem wide_of_uniform (answer : UniformCoclass.{u}) : EventuallyFewWide.{u} := by
  intro a
  obtain ⟨r,hr⟩ := answer a
  refine ⟨r,0,?_⟩
  intro p n e hp _ he G _ _ hg hk
  have bound := hr p n e hp he G hg hk
  have eq := coclass_sum G hp hg
  have st : wide G p ⊆ Finset.range (Group.nilpotencyClass G) :=
    Finset.filter_subset _ _
  have hle : (wide G p).card ≤ ∑ i ∈ Finset.range (Group.nilpotencyClass G),
      (width G p i - 1) := by
    calc
      _ = ∑ _i ∈ wide G p, 1 := by simp
      _ ≤ ∑ i ∈ wide G p, (width G p i - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hw : 2 ≤ width G p i := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg st (fun _ _ _ => Nat.zero_le _)
  omega

theorem reduction_iff (order : PolynomialOrder.{u}) :
    UniformCoclass.{u} ↔ EventuallyFewWide.{u} :=
  ⟨wide_of_uniform, uniform_of_order_and_wide order⟩

end Kourovka1489

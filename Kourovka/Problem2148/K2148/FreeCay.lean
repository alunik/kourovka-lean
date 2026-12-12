import K2148.Projection
import K2148.Metric
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Group.Torsion

/-! The free group on the two letters has a proper 0-thin Cayley metric. -/

namespace K2148

open FreeGroup

theorem letter_infinite {α : Type} (a : α) : ∀ j : ℤ, (FreeGroup.of a)^j = 1 → j = 0 := by
  classical
  intro j h
  have he := congrArg FreeGroup.norm h
  simpa using he

theorem free_independent {i j : ℤ} (hi : i ≠ 0) :
    (FreeGroup.of false) * (FreeGroup.of true)^i * (FreeGroup.of false)⁻¹ ≠
      (FreeGroup.of true)^j := by
  intro he
  let f : Ground →* Ground := FreeGroup.lift (fun b => if b then FreeGroup.of true else 1)
  have hf : (FreeGroup.of true)^i = (FreeGroup.of true)^j := by
    simpa [f] using congrArg f he
  rw [← hf, ← conj_zpow] at he
  have h := zpow_left_injective hi he
  have hc : Commute (FreeGroup.of false) (FreeGroup.of true) := by
    change FreeGroup.of false * FreeGroup.of true = FreeGroup.of true * FreeGroup.of false
    exact mul_inv_eq_iff_eq_mul.mp h
  exact Bool.false_ne_true (FreeGroup.eq_of_commute_of_of hc)

namespace FreeCay

/-- Equality in the word-length bound says the concatenation needs no reduction. -/
private theorem no_loss (a b : Ground) :
    norm (a⁻¹ * b) = norm a + norm b ↔ IsReduced (a⁻¹.toWord ++ b.toWord) := by
  have hl : (a⁻¹.toWord ++ b.toWord).length = norm a + norm b := by
    rw [List.length_append]
    exact congrArg (· + norm b) norm_inv_eq
  constructor
  · intro he
    have hw := (toWord_mul_sublist a⁻¹ b).eq_of_length (he.trans hl.symm)
    rw [← hw]
    exact isReduced_toWord
  · intro hr
    change (a⁻¹ * b).toWord.length = _
    rw [toWord_mul, hr.reduce_eq, hl]

/-- A reduced path through the identity is characterized by its two initial letters. -/
private theorem branches (a b : Ground) :
    norm (a⁻¹ * b) = norm a + norm b ↔
      ¬ ∃ t, a.toWord.head? = some t ∧ b.toWord.head? = some t := by
  rw [no_loss, toWord_inv]
  have ha := isReduced_toWord (x := a⁻¹)
  have hb := isReduced_toWord (x := b)
  rw [toWord_inv] at ha
  cases h1 : a.toWord with
  | nil => simp [hb]
  | cons u us =>
    rw [h1, invRev_cons] at ha
    rw [invRev_cons]
    cases h2 : b.toWord with
    | nil => simp [ha]
    | cons v vs =>
      rw [h2] at hb
      obtain ⟨u, i⟩ := u
      obtain ⟨v, j⟩ := v
      change IsReduced (invRev us ++ [(u, !i)]) at ha
      change IsReduced ((invRev us ++ [(u, !i)]) ++ ((v,j)::vs)) ↔ _
      unfold FreeGroup.IsReduced at ha hb ⊢
      rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
      simp only [ha, hb, true_and, and_true, List.head?_cons, Option.some.injEq]
      cases i <;> cases j <;> simp <;> grind

/-- Removing the common vertex splits paths into branches. -/
private theorem tripod (u v t : Ground) (h : norm (u⁻¹ * v) = norm u + norm v) :
    norm (u⁻¹ * t) = norm u + norm t ∨ norm (t⁻¹ * v) = norm t + norm v := by
  rw [branches] at h
  rw [branches, branches]
  by_cases h' : ∃ s, u.toWord.head? = some s ∧ t.toWord.head? = some s
  · obtain ⟨s, hu, ht⟩ := h'
    right
    rintro ⟨r, hr, hv⟩
    exact h ⟨r, hu.trans (ht.symm.trans hr), hv⟩
  · exact .inl h'

private theorem cut (g : Ground) (i : ℕ) (hi : i ≤ norm g) :
    ∃ p q : Ground, p * q = g ∧ norm p = i ∧ norm p + norm q = norm g := by
  let p := mk (g.toWord.take i)
  let q := mk (g.toWord.drop i)
  have hpq : p * q = g := by
    unfold p q
    rw [mul_mk, List.take_append_drop, mk_toWord]
  have h1 : norm p ≤ i :=
    (norm_mk_le (L₁ := g.toWord.take i)).trans (by simp)
  have h2 : norm q ≤ norm g - i :=
    (norm_mk_le (L₁ := g.toWord.drop i)).trans (by rw [List.length_drop]; exact le_rfl)
  have h3 := norm_mul_le p q
  rw [hpq] at h3
  exact ⟨p, q, hpq, by omega, by omega⟩

private theorem reverse_length (a b : Ground) : norm (a⁻¹ * b) = norm (b⁻¹ * a) := by
  rw [← norm_inv_eq (x := a⁻¹ * b), mul_inv_rev, inv_inv]

variable {G : Type} [Group G] (e : G ≃* Ground)

/-- Reduced word distance transported along an isomorphism. -/
private def cay : Cay G where
  d x y := norm ((e x)⁻¹ * e y)
  self x := by simp
  sep := by
    intro x y h
    exact e.injective (inv_mul_eq_one.mp (norm_eq_zero.mp h))
  symm x y := reverse_length _ _
  tri x y z := by
    simpa [mul_assoc] using norm_mul_le ((e x)⁻¹ * e y) ((e y)⁻¹ * e z)
  left g x y := by simp [mul_assoc]
  split x y i hi := by
    obtain ⟨p, q, hpq, hp, hq⟩ := cut ((e x)⁻¹ * e y) i hi
    obtain ⟨z, hz⟩ := e.surjective (e x * p)
    have hxz : (e x)⁻¹ * e z = p := by rw [hz, inv_mul_cancel_left]
    have hzy : (e z)⁻¹ * e y = q := by
      rw [hz, mul_inv_rev, mul_assoc, ← hpq, inv_mul_cancel_left]
    exact ⟨z, by rw [hxz, hp], by rw [hxz, hzy, hq]⟩

private theorem proper : (cay e).Proper := by
  intro x r
  apply ((List.finite_length_le (Bool × Bool) r).image
    (fun l => e.symm (e x * FreeGroup.mk l))).subset
  intro y hy
  exact ⟨((e x)⁻¹ * e y).toWord, hy, by simp only [mk_toWord, mul_inv_cancel_left, e.symm_apply_apply]⟩

private theorem through (a b x : G) :
    (cay e).Between a b x ↔
    norm (((e x)⁻¹ * e a)⁻¹ * ((e x)⁻¹ * e b)) =
      norm ((e x)⁻¹ * e a) + norm ((e x)⁻¹ * e b) := by
  change norm ((e a)⁻¹ * e x) + norm ((e x)⁻¹ * e b) = norm ((e a)⁻¹ * e b) ↔ _
  rw [reverse_length (e a) (e x), mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, eq_comm]

private theorem thin : (cay e).Thin 0 := by
  intro a b c x h
  refine ⟨x, ?_, (cay e).self x |>.le⟩
  rw [through e a c x, through e c b x]
  exact tripod _ _ _ ((through e a b x).mp h)

end FreeCay

/-- The initial projected group has the geometry of its free Cayley tree. -/
theorem freeCay : ∃ X : Cay (Ground ⧸ (⊥ : Subgroup Ground)), X.Proper ∧ X.Thin 0 := by
  let e : (Ground ⧸ (⊥ : Subgroup Ground)) ≃* Ground := QuotientGroup.quotientBot
  exact ⟨FreeCay.cay e, FreeCay.proper e, FreeCay.thin e⟩

end K2148

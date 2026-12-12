import K2148.Quasi
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Find

/-! Lifting a genus-g relation through a filling and minimizing its number of holes. -/

namespace K2148

variable {E : Type} [Group E]

/-- Minimality is at fixed genus and central exponent. Competitors may have
zero exponents, so deleting a zero hole always contradicts minimality. -/
def MinimalHoles (N : Subgroup E) (u z : E) (r : ℤ) (g m : ℕ) : Prop :=
  ∀ (A : List (E × E)) (S : List (E × ℤ)), A.length = g →
    (handles A * holes S u)⁻¹ * z ^ r ∈ N → m ≤ S.length

private theorem conjugate_singleton {x u : E}
    (h : x ∈ Group.conjugatesOfSet ({u} : Set E)) : ∃ t : E, t * u * t⁻¹ = x := by
  obtain ⟨v, hv, hc⟩ := Group.mem_conjugatesOfSet_iff.mp h
  rw [Set.mem_singleton_iff] at hv
  subst v
  exact isConj_iff.mp hc

/-- The normal closure consists of finite products of conjugated powers.
Induction by multiplication on the left only needs exponents 1 and -1. -/
theorem holes_of_normalClosure {u x : E}
    (h : x ∈ Subgroup.normalClosure ({u} : Set E)) :
    ∃ T : List (E × ℤ), (∀ t ∈ T, t.2 ≠ 0) ∧ holes T u = x := by
  unfold Subgroup.normalClosure at h
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨[], by simp, rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨t, rfl⟩ := conjugate_singleton hx
    obtain ⟨S, hS, rfl⟩ := ih
    refine ⟨(t, 1) :: S, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨one_ne_zero, hS⟩
    · change t * u ^ (1 : ℤ) * t⁻¹ * holes S u = _
      rw [zpow_one]
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨t, rfl⟩ := conjugate_singleton hx
    obtain ⟨S, hS, rfl⟩ := ih
    refine ⟨(t, -1) :: S, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨(by decide : (-1 : ℤ) ≠ 0), hS⟩
    · change t * u ^ (-1 : ℤ) * t⁻¹ * holes S u = _
      rw [zpow_neg_one, conj_inv]

/-- Separate the new normal closure from the old kernel, with the old
kernel on the right to match the order of the polygon boundary. -/
theorem lift_relation {N : Subgroup E} [N.Normal] {u z : E} {r : ℤ}
    {L : List (E × E)}
    (h : (handles L)⁻¹ * z ^ r ∈ N ⊔ Subgroup.normalClosure ({u} : Set E)) :
    ∃ T : List (E × ℤ), (∀ t ∈ T, t.2 ≠ 0) ∧ (handles L * holes T u)⁻¹ * z ^ r ∈ N := by
  rw [sup_comm, Subgroup.mem_sup_of_normal_right] at h
  obtain ⟨x, hx, y, hy, he⟩ := h
  obtain ⟨T, hT, rfl⟩ := holes_of_normalClosure hx
  refine ⟨T, hT, ?_⟩
  rw [mul_inv_rev, mul_assoc, ← he, inv_mul_cancel_left]
  exact hy

theorem MinimalHoles.nonzero {N : Subgroup E} {u z : E} {r : ℤ}
    {A : List (E × E)} {S : List (E × ℤ)}
    (hm : MinimalHoles N u z r A.length S.length)
    (h : (handles A * holes S u)⁻¹ * z ^ r ∈ N) : ∀ t ∈ S, t.2 ≠ 0 := by
  intro t ht ht₀
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem ht
  have hshort : (handles A * holes (P ++ Q) u)⁻¹ * z ^ r ∈ N := by
    simpa [holes, ht₀] using h
  have hle := hm A (P ++ Q) rfl hshort
  simp only [List.length_append, List.length_cons, Nat.add_succ] at hle
  exact Nat.not_succ_le_self _ hle

/-- First lift a relation and then minimize over all choices of handle letters
and conjugates, keeping only the genus and the target power fixed. -/
theorem min_relation {N : Subgroup E} [N.Normal] {u z : E} {r : ℤ}
    {L : List (E × E)}
    (h : (handles L)⁻¹ * z ^ r ∈ N ⊔ Subgroup.normalClosure ({u} : Set E)) :
    ∃ (L' : List (E × E)) (T : List (E × ℤ)), L'.length = L.length ∧
      (∀ t ∈ T, t.2 ≠ 0) ∧ (handles L' * holes T u)⁻¹ * z ^ r ∈ N ∧
      MinimalHoles N u z r L'.length T.length := by
  classical
  let P (m : ℕ) := ∃ (A : List (E × E)) (S : List (E × ℤ)),
    A.length = L.length ∧ S.length = m ∧ (handles A * holes S u)⁻¹ * z ^ r ∈ N
  obtain ⟨T, _, hT⟩ := lift_relation h
  have hp : ∃ m, P m := ⟨T.length, L, T, rfl, rfl, hT⟩
  obtain ⟨A, S, hA, hS, hrel⟩ := Nat.find_spec hp
  have hm : MinimalHoles N u z r A.length S.length := by
    intro B V hB hV
    rw [hS]
    exact Nat.find_min' hp ⟨B, V, hB.trans hA, rfl, hV⟩
  exact ⟨A, S, hA, hm.nonzero hrel, hrel, hm⟩

end K2148

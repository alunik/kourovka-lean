import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Count subset orbits using the first membership index of a set and its complement. -/

namespace Neumann

open scoped Pointwise

/-- An upper set of a well-order is empty or starts at one index. -/
private theorem upper_set_code {α : Type} [LinearOrder α] [WellFoundedLT α]
    (R : α → Prop) (inc : ∀ a b, a < b → R a → R b) :
    ∃ i : Option α, ∀ a, R a ↔ ∃ b, i = some b ∧ b ≤ a := by
  by_cases h : {a | R a}.Nonempty
  · let b := wellFounded_lt.min _ h
    have hb : R b := wellFounded_lt.min_mem _ h
    refine ⟨some b, fun a => ⟨fun ha => ?_, ?_⟩⟩
    · exact ⟨b, rfl, WellFoundedLT.min_le (s := {a | R a}) ha⟩
    · rintro ⟨c, hc, hca⟩
      have e : b = c := Option.some.inj hc
      subst c
      rcases lt_or_eq_of_le hca with hlt | rfl
      · exact inc b a hlt hb
      · exact hb
  · refine ⟨none, fun a => ⟨fun ha => (h ⟨a, ha⟩).elim, ?_⟩⟩
    rintro ⟨b, hbad, _⟩
    cases hbad

private theorem orbit_eq_iff_image {Ω : Type} (G : Subgroup (Equiv.Perm Ω)) (A B : Set Ω) :
    Quotient.mk (MulAction.orbitRel G (Set Ω)) A =
      Quotient.mk (MulAction.orbitRel G (Set Ω)) B ↔
    ∃ g : Equiv.Perm Ω, g ∈ G ∧ g '' A = B := by
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g.val, g.property, h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, hg⟩, h⟩

/-- Separating witnesses give the lower bound. For the upper bound, the two first
membership indices and countably many auxiliary labels suffice to identify the orbit. -/
theorem orbit_count {Ω α : Type} [LinearOrder α] [WellFoundedLT α] [Infinite α]
    (G : Subgroup (Equiv.Perm Ω)) (P : α → Set Ω → Prop) (J : Set Ω → Prop)
    (mono : ∀ a b, a < b → ∀ X, P a X → P b X)
    (sep : ∀ a, ∃ X, ¬ P a X ∧ ∀ b, a < b → P b X)
    (inv : ∀ g : Equiv.Perm Ω, g ∈ G → ∀ a X, P a (g '' X) ↔ P a X)
    (matchSets : ∀ A B : Set Ω, (A.Finite ↔ B.Finite) → A.ncard = B.ncard →
      ((Aᶜ).Finite ↔ (Bᶜ).Finite) → (Aᶜ).ncard = (Bᶜ).ncard →
      (J A ↔ J B) → (J Aᶜ ↔ J Bᶜ) →
      (∀ a, P a A ↔ P a B) → (∀ a, P a Aᶜ ↔ P a Bᶜ) →
      ∃ g : Equiv.Perm Ω, g ∈ G ∧ g '' A = B) :
    Cardinal.mk (Quotient (MulAction.orbitRel G (Set Ω))) = Cardinal.mk α := by
  classical
  apply le_antisymm
  · have hcut : ∀ X : Set Ω, ∃ i : Option α, ∀ a, P a X ↔ ∃ b, i = some b ∧ b ≤ a :=
      fun X => upper_set_code (fun a => P a X) (fun a b h => mono a b h X)
    obtain ⟨idx, hidx⟩ := Classical.axiomOfChoice hcut
    let C := Option α × Bool × ℕ × Bool
    let code : Set Ω → C := fun X => (idx X, decide X.Finite, X.ncard, decide (J X))
    have same (X Y : Set Ω) (h : code X = code Y) :
        (X.Finite ↔ Y.Finite) ∧ X.ncard = Y.ncard ∧ (J X ↔ J Y) ∧ ∀ a, P a X ↔ P a Y := by
      simp only [code, C, Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨hi, hf, hn, hj⟩ := h
      refine ⟨hf, hn, hj, fun a => ?_⟩
      rw [hidx X a, hidx Y a, hi]
    -- The labels need only distinguish a choice of orbit representatives.
    let pairCode : Quotient (MulAction.orbitRel G (Set Ω)) → C × C :=
      fun q => (code q.out, code q.outᶜ)
    refine le_trans (Cardinal.mk_le_of_injective (f := pairCode) ?_) ?_
    · intro q r h
      obtain ⟨hf, hn, hj, hp⟩ := same q.out r.out (congrArg Prod.fst h)
      obtain ⟨hfc, hnc, hjc, hpc⟩ := same q.outᶜ r.outᶜ (congrArg Prod.snd h)
      have he := (orbit_eq_iff_image G q.out r.out).mpr
        (matchSets q.out r.out hf hn hfc hnc hj hjc hp hpc)
      exact (Quotient.out_eq q).symm.trans (he.trans (Quotient.out_eq r))
    · have hm := Cardinal.aleph0_le_mk α
      have hc : Cardinal.mk C ≤ Cardinal.mk α := by
        change Cardinal.mk (Option α × Bool × ℕ × Bool) ≤ _
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_option,
          Cardinal.add_eq_left hm (Cardinal.one_le_aleph0.trans hm)]
        exact Cardinal.mul_le_of_le hm le_rfl (Cardinal.mk_le_aleph0.trans hm)
      rw [Cardinal.mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_le_of_le hm hc hc
  · obtain ⟨X, hX⟩ := Classical.axiomOfChoice sep
    let orb := Quotient.mk (MulAction.orbitRel G (Set Ω))
    have distinct (a b : α) (hab : a < b) : orb (X a) ≠ orb (X b) := by
      intro h
      obtain ⟨g, hg, he⟩ := (orbit_eq_iff_image G (X a) (X b)).mp h
      have hb := (inv g hg b (X a)).mpr ((hX a).2 b hab)
      rw [he] at hb
      exact (hX b).1 hb
    apply Cardinal.mk_le_of_injective (f := fun a => orb (X a))
    intro a b h
    exact le_antisymm (le_of_not_gt fun hba => distinct b a hba h.symm)
      (le_of_not_gt fun hab => distinct a b hab h)

end Neumann

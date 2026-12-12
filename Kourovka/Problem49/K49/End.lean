import K49.Intrinsic
import K49.Step
import K49.Seed

/-! Full abstract automorphism groups at finite stages, starting at the given group. -/
noncomputable section
namespace K49

/-- Stage zero is G. All later stages use the entire group of multiplicative
self-equivalences. The bundle carries the group structure at each stage. -/
def tower (G : Type) [Group G] : ℕ → GrpCat.{0}
  | 0 => GrpCat.of G
  | n+1 => GrpCat.of (MulAut (tower G n))

theorem tower_zero (G : Type) [Group G] : tower G 0 = GrpCat.of G := rfl

theorem tower_succ (G : Type) [Group G] (n : ℕ) :
    tower G (n+1) = GrpCat.of (MulAut (tower G n)) := rfl

/-- At the first positive stage the coefficient is one and thereafter it doubles. -/
theorem stage_certificate
    (propagate : ∀ {B : Type} [Group B] {k : ℕ}, Data B k → Nonempty (Data (MulAut B) (2*k)))
    {G : Type} [Group G] (first : Nonempty (Data (MulAut G) 1)) (n : ℕ) :
    Nonempty (Data (tower G (n+1)) (2^n)) := by
  induction n with
  | zero => exact first
  | succ n ih =>
    obtain ⟨d⟩ := ih
    rw [pow_succ, Nat.mul_comm]
    exact propagate d

theorem stage_injective : Function.Injective (fun n : ℕ => (2 : ℕ)^n) := by
  have h : StrictMono (fun n : ℕ => (2 : ℕ)^n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ]
    have hpos : 0 < (2 : ℕ)^n := by positivity
    omega
  exact h.injective

end K49

/-! Negative answer to Kourovka 4.9, with all positive stages pairwise nonisomorphic. -/
namespace K49

/-- The index of a positive stage is an invariant of its abstract isomorphism type. -/
theorem stage_index {G : Type} [Group G] (first : Nonempty (Data (MulAut G) 1))
    {i j : ℕ} (a : tower G (i+1) ≃* tower G (j+1)) : i = j := by
  obtain ⟨d⟩ := stage_certificate step first i
  obtain ⟨d'⟩ := stage_certificate step first j
  exact stage_injective (d.unique d' a)

/-- A finitely generated torsion-free nilpotent group whose full automorphism
groups at any two distinct positive stages are abstractly nonisomorphic. -/
theorem kourovka_4_9_negative :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsMulTorsionFree G ∧ Group.IsNilpotent G ∧
      ∀ i j : ℕ, i ≠ j → ¬ Nonempty (tower G (i+1) ≃* tower G (j+1)) := by
  obtain ⟨G,inst,hfg,htf,hnil,first⟩ := seed
  refine ⟨G,inst,hfg,htf,hnil,?_⟩
  rintro i j h ⟨a⟩
  exact h (stage_index first a)

end K49

#print axioms K49.kourovka_4_9_negative

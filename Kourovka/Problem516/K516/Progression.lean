import K516.Basic

/-! The arithmetic progression input to the pentagon construction. -/
namespace K516

structure ProgRule where
  α : ℤ
  p : ℤ
  β : ℤ
  q : ℤ
  p_pos : 0 < p
  q_pos : 0 < q

def ProgRule.src (R : ProgRule) (k : ℤ) : ℤ := R.α + R.p * k
def ProgRule.dst (R : ProgRule) (k : ℤ) : ℤ := R.β + R.q * k

def progStep {r : ℕ} (rule : Fin r → ProgRule) (x y : ℤ) : Prop :=
  ∃ i k, x = (rule i).src k ∧ y = (rule i).dst k

structure Progressions where
  r : ℕ
  rule : Fin r → ProgRule
  τ : ℤ
  N : ℕ → ℕ
  computable : Computable N
  disjoint : ∀ i j k l, (rule i).src k = (rule j).src l → i = j
  terminal : ∀ i k, (rule i).src k ≠ τ
  nonRE : ¬ REPred fun n => ¬Relation.EqvGen (progStep rule) (N n : ℤ) τ

abbrev Progressions.step (P : Progressions) : ℤ → ℤ → Prop := progStep P.rule

end K516

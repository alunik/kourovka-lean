import K1411.Normal
import K1411.Tags
import K1411.Generate

noncomputable section
namespace K1411
open Matrix

def turn {A : Type} [CommRing A] : SL₂ A :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma lower_as_upper {A : Type} [CommRing A] (r : A) :
    lo r = turn * up (-r) * turn⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [mul_entry, mul_entry]
  fin_cases i <;> fin_cases j <;> simp [turn, up, lo]

lemma turn_const : (turn : P) ∈ consts := by
  apply const_of_deg
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turn]

lemma up_borel (r : Polynomial K) : up r ∈ borel := by
  change up r 1 0 = 0
  rfl

/-- Right multipliers for which one path sum works uniformly at every integral
left translate of a given starting point. The equivalence keeps the reverse path. -/
def transports : Subgroup P where
  carrier := {p | ∀ g : P, ∃ z : V, ∀ (a : G) (w : V),
    Normal flag (emb a * g) w ↔ Normal flag (emb a * (g*p)) (w+z)}
  one_mem' := fun _ => ⟨0, fun _ _ => by simp⟩
  mul_mem' := by
    intro p q hp hq g
    obtain ⟨x,hx⟩ := hp g
    obtain ⟨y,hy⟩ := hq (g*p)
    refine ⟨x+y, fun a w => ?_⟩
    rw [← mul_assoc g p q, ← add_assoc]
    exact (hx a w).trans (hy a (w+x))
  inv_mem' := by
    intro p hp g
    obtain ⟨x,hx⟩ := hp (g*p⁻¹)
    refine ⟨-x, fun a w => ?_⟩
    simpa only [inv_mul_cancel_right, add_assoc, neg_add_cancel, add_zero] using
      (hx a (w + -x)).symm

theorem transports_all (p : P) : p ∈ transports := by
  have hU (r : Polynomial K) : up r ∈ transports := by
    intro g
    refine ⟨flag (g * up r) - flag g, fun a w => ?_⟩
    have h := Normal.iffB flag_right (emb a * g) (up r) w (up_borel r)
    rw [mul_assoc, flag_left, flag_left] at h
    exact h
  have hT : (turn : P) ∈ transports := by
    intro g
    refine ⟨0, fun a w => ?_⟩
    rw [add_zero, ← mul_assoc]
    exact Normal.iffC _ _ _ turn_const
  have hall : elementary (Polynomial K) ≤ transports := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact hU a
    · rw [lower_as_upper]
      exact transports.mul_mem (transports.mul_mem hT (hU _)) (transports.inv_mem hT)
  exact hall (by rw [elementary_poly]; exact Subgroup.mem_top _)

theorem uniform_sum (b : G) : ∃ z : V, ∀ (a : G) (w : V),
    Normal flag (emb a) w ↔ Normal flag (emb (a*b)) (w+z) := by
  obtain ⟨z,h⟩ := transports_all (emb b) 1
  refine ⟨z, fun a w => ?_⟩
  simpa only [mul_one, one_mul, map_mul] using h a w

def score (g : G) : V := (uniform_sum g).choose

lemma score_iff (a b : G) (w : V) :
    Normal flag (emb a) w ↔ Normal flag (emb (a*b)) (w + score b) :=
  (uniform_sum b).choose_spec a w

lemma score_normal (a : G) : Normal flag (emb a) (score a) := by
  have h : Normal flag (emb 1) 0 := by rw [map_one]; exact .base consts.one_mem
  simpa only [one_mul, zero_add] using (score_iff 1 a 0).mp h

lemma score_eq {a : G} {w : V} (h : Normal flag (emb a) w) : score a = w := by
  have h' := (score_iff 1 a (w - score a)).mpr (by rw [one_mul, sub_add_cancel]; exact h)
  exact (sub_eq_zero.mp (h'.unique_at_one (map_one emb))).symm

theorem score_mul (a b : G) : score (a*b) = score a + score b :=
  score_eq ((score_iff a b (score a)).mp (score_normal a))

end K1411

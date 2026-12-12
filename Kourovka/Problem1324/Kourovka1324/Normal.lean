import Kourovka1324.Base

noncomputable section
open Set
namespace K1324
namespace NF
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G] [LinearOrder I]
  [OrderBot I] {B : Subgroup G}
  (R : Ranks G I B)

theorem one : R.r 1 = ⊥ := (R.base _).mpr B.one_mem

theorem mul_low (x h : G) (lh : R.r h < R.r x) : R.r (x * h) = R.r x := by
  apply le_antisymm
  · exact (R.mul x h).trans (max_le le_rfl lh.le)
  by_contra! hd
  have ht := R.mul (x * h) h⁻¹
  rw [R.inv, mul_inv_cancel_right] at ht
  exact (not_lt_of_ge ht) (max_lt hd lh)

def pick (s : Set G) := Classical.epsilon fun t => t ∈ s

def rep (x : G) := pick {t | R.r (t⁻¹ * x) < R.r x}

def rest (x : G) := (rep R x)⁻¹ * x

theorem rest_lt (x : G) (hx : ⊥ < R.r x) : R.r (rest R x) < R.r x := by
  have h : ∃ t : G, t ∈ {t : G | R.r (t⁻¹ * x) < R.r x} :=
    ⟨x, by simpa [one R] using hx⟩
  exact Classical.epsilon_spec h

theorem rep_mul (x h : G) (lh : R.r h < R.r x) : rep R (x * h) = rep R x := by
  unfold rep
  rw [mul_low R _ _ lh]
  congr 1
  ext z
  simp only [mem_ofPred_eq, ← mul_assoc]
  constructor
  · intro hz
    have hm := R.mul (z⁻¹ * x * h) h⁻¹
    rw [mul_inv_cancel_right, R.inv] at hm
    exact hm.trans_lt (max_lt hz lh)
  · exact fun hz => (R.mul _ _).trans_lt (max_lt hz lh)

local instance rankRel [WellFoundedLT I] : WellFoundedRelation I := ⟨(· < ·), wellFounded_lt⟩

def num [WellFoundedLT I] (a : I) (x : G) : ℕ :=
  if h : a < R.r x then num a (rest R x) + 1 else 0
termination_by R.r x
decreasing_by exact rest_lt R x (bot_le.trans_lt h)

def cut : ℕ → G → G
  | 0, _ => 1
  | m+1, x => rep R x * cut m (rest R x)

variable [WellFoundedLT I]

theorem num_eq (a : I) (x : G) (h : a < R.r x) :
    num R a x = num R a (rest R x) + 1 := by rw [num, dite_eq_left h]

theorem num_zero (a : I) (x : G) : num R a x = 0 ↔ R.r x ≤ a := by
  rw [num]
  split <;> simp_all [not_lt]

theorem num_mono {a b : I} (hab : a ≤ b) (x : G) : num R b x ≤ num R a x := by
  by_cases h : b < R.r x
  · rw [num_eq R _ _ h, num_eq R _ _ (hab.trans_lt h)]
    exact Nat.succ_le_succ (num_mono hab (rest R x))
  · rw [(num_zero R _ _).mpr (le_of_not_gt h)]
    exact Nat.zero_le _
termination_by R.r x
decreasing_by exact rest_lt R x (bot_le.trans_lt h)

theorem tail_mem (a : I) (x : G) : R.r ((cut R (num R a x) x)⁻¹ * x) ≤ a := by
  by_cases h : a < R.r x
  · rw [num_eq R _ _ h, cut, mul_inv_rev, mul_assoc]
    exact tail_mem a (rest R x)
  · rw [(num_zero R _ _).mpr (le_of_not_gt h), cut, inv_one, one_mul]
    exact le_of_not_gt h
termination_by R.r x
decreasing_by exact rest_lt R x (bot_le.trans_lt h)

theorem keep (a : I) (x h : G) (hh : R.r h ≤ a) :
    num R a (x * h) = num R a x ∧
      cut R (num R a x) (x * h) = cut R (num R a x) x := by
  by_cases hx : a < R.r x
  · have lh := hh.trans_lt hx
    have hr : rest R (x * h) = rest R x * h := by
      simp only [rest, rep_mul R _ _ lh, mul_assoc]
    obtain ⟨h₁,h₂⟩ := keep a (rest R x) h hh
    rw [num_eq R a (x * h) (by rwa [mul_low R _ _ lh]), num_eq R a x hx, hr,
      h₁, cut, cut, rep_mul R _ _ lh, hr, h₂]
    exact ⟨rfl,rfl⟩
  · have hle := le_of_not_gt hx
    rw [(num_zero R _ _).mpr hle, (num_zero R _ _).mpr ((R.mul _ _).trans (max_le hle hh))]
    exact ⟨rfl,rfl⟩
termination_by R.r x
decreasing_by exact rest_lt R x (bot_le.trans_lt hx)

theorem short (d : ℕ) (x : G) (hd : d ≤ num R ⊥ x) :
    R.r ((cut R d x)⁻¹ * x) ≤ R.r x ∧
      (0 < d → R.r ((cut R d x)⁻¹ * x) < R.r x) := by
  induction d generalizing x with
  | zero => simp [cut]
  | succ d ih =>
    have hx : ⊥ < R.r x := lt_of_not_ge fun h => by
      rw [(num_zero R _ _).mpr h] at hd
      omega
    rw [num_eq R _ _ hx] at hd
    rw [cut, mul_inv_rev, mul_assoc]
    have hh := (ih (rest R x) (Nat.le_of_succ_le_succ hd)).1.trans_lt (rest_lt R x hx)
    exact ⟨hh.le, fun _ => hh⟩

theorem consistent (d : ℕ) (x y : G) (hd : 0 < d)
    (hx : d ≤ num R ⊥ x) (hy : d ≤ num R ⊥ y)
    (he : cut R d x = cut R d y) : R.r x = R.r y ∧ R.r (x⁻¹ * y) < R.r x := by
  have ha := (short R d x hx).2 hd
  have hb := (short R d y hy).2 hd
  rw [← he] at hb
  have hm := R.mul ((cut R d x)⁻¹ * x)⁻¹ ((cut R d x)⁻¹ * y)
  rw [R.inv] at hm
  have ht := hm.trans_lt (max_lt (ha.trans_le (le_max_left _ (R.r y)))
    (hb.trans_le (le_max_right (R.r x) _)))
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at ht
  have eq : R.r x = R.r y := by
    rcases le_total (R.r y) (R.r x) with h | h
    · rw [max_eq_left h] at ht
      simpa using (mul_low R x _ ht).symm
    · rw [max_eq_right h, ← R.inv (x⁻¹ * y), mul_inv_rev, inv_inv] at ht
      simpa using mul_low R y _ ht
  rw [← eq, max_self] at ht
  exact ⟨eq, ht⟩

def words : Words R where
  n := num R
  cut := cut R
  zero := num_zero R
  mono := num_mono R
  tail_mem := tail_mem R
  keep := keep R
  consistent := consistent R

end NF
end K1324

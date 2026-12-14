import K739.Projective

/-! The left regular action on the finite image preserves the kernel and
makes every cycle of a given generator have the same length. -/

noncomputable section
open Equiv
namespace K739

variable {G X : Type} [Group G]

/-- Pull back the left regular action of the image along the quotient map. -/
def leftReg (q : G →* Perm X) : G →* Perm q.range :=
  (MulAction.toPermHom q.range q.range).comp q.rangeRestrict

theorem leftReg_apply_val (q : G →* Perm X) (g : G) (x : q.range) :
    (leftReg q g x).val = q g * x.val := rfl

theorem leftReg_fix_iff (q : G →* Perm X) (g : G) (x : q.range) :
    leftReg q g x = x ↔ q g = 1 := by
  rw [Subtype.ext_iff, leftReg_apply_val]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul x.val).symm)
  · intro h
    rw [h, one_mul]

theorem ker_leftReg (q : G →* Perm X) : (leftReg q).ker = q.ker := by
  apply SetLike.ext
  intro g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro hg
    apply (leftReg_fix_iff q g 1).mp
    rw [hg, Perm.one_apply]
  · intro hg
    exact Equiv.ext fun x => (leftReg_fix_iff q g x).mpr hg

/-- Every orbit of the permutation has length exactly n. -/
def FreeOrder (g : Perm X) (n : ℕ) : Prop :=
  g ^ n = 1 ∧ ∀ i : ℕ, 0 < i → i < n → ∀ x : X, (g ^ i) x ≠ x

theorem freeOrder_leftReg (q : G →* Perm X) (g : G) {n : ℕ} (h : orderOf (q g) = n) :
    FreeOrder (leftReg q g) n := by
  constructor
  · rw [← map_pow, ← MonoidHom.mem_ker, ker_leftReg, MonoidHom.mem_ker, map_pow, ← h]
    exact pow_orderOf_eq_one _
  · intro i hi ht x he
    rw [← map_pow, leftReg_fix_iff, map_pow] at he
    exact pow_ne_one_of_lt_orderOf hi.ne' (by rwa [h]) he

theorem free_generators {p : ℕ} [Fact p.Prime] (q : Pres p 1 2 →* Perm (Pt p))
    (ha : q (PresentedGroup.of false) = A p) (hb : q (PresentedGroup.of true) = B p) :
    let a := leftReg q (PresentedGroup.of false)
    let b := leftReg q (PresentedGroup.of true)
    FreeOrder a p ∧ FreeOrder b 2 ∧ FreeOrder (a * b) 3 := by
  dsimp only
  refine ⟨freeOrder_leftReg q _ ?_, freeOrder_leftReg q _ ?_, ?_⟩
  · rw [ha]
    apply orderOf_eq_prime (projective_A_order p)
    intro h
    have e := congrArg (fun g : Perm (Pt p) => g (some 0)) h
    change some (0 + 1 : ZMod p) = some 0 at e
    simp at e
  · rw [hb]
    apply orderOf_eq_prime (projective_B_sq p)
    intro h
    have e := congrArg (fun g : Perm (Pt p) => g none) h
    change some (0 : ZMod p) = none at e
    contradiction
  · rw [← map_mul]
    apply freeOrder_leftReg
    rw [map_mul, ha, hb]
    apply orderOf_eq_prime (projective_AB_cube p)
    intro h
    have e := congrArg (fun g : Perm (Pt p) => g none) h
    change some (0 + 1 : ZMod p) = none at e
    contradiction

end K739

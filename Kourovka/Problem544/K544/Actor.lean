import K544.Common

/-! The binary matrix group and the exact commutator length of its distinguished element. -/

namespace K544
namespace MatrixActor

open Matrix

abbrev V (k : ℕ) := Fin (2 * k) → ZMod 2
abbrev M (k : ℕ) := Matrix (Fin (2 * k)) (Fin (2 * k)) (ZMod 2)

@[ext]
structure H (k : ℕ) where
  x : V k
  y : V k
  z : M k
  deriving Fintype

variable {k : ℕ}

instance : One (H k) := ⟨⟨0, 0, 0⟩⟩
instance : Mul (H k) := ⟨fun a b =>
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + vecMulVec a.x b.y⟩⟩
instance : Inv (H k) := ⟨fun a =>
  ⟨-a.x, -a.y, -a.z + vecMulVec a.x a.y⟩⟩

theorem mul_def (a b : H k) : a * b =
    ⟨a.x + b.x, a.y + b.y, a.z + b.z + vecMulVec a.x b.y⟩ := rfl

theorem inv_def (a : H k) : a⁻¹ =
    ⟨-a.x, -a.y, -a.z + vecMulVec a.x a.y⟩ := rfl

theorem one_def : (1 : H k) = ⟨0, 0, 0⟩ := rfl

instance : Group (H k) where
  mul_assoc a b c := by
    apply H.ext <;> simp only [mul_def, add_vecMulVec, vecMulVec_add] <;> abel
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  inv_mul_cancel a := by
    apply H.ext <;> simp only [mul_def, one_def, inv_def, neg_vecMulVec] <;> abel

def proj : H k →* Multiplicative (D k) where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ker_coords (h : H k) (hh : proj h = 1) : h.x = 0 ∧ h.y = 0 :=
  Prod.mk.inj (show (h.x, h.y) = (0, 0) from hh)

def pair (a b : H k) : M k := vecMulVec a.x b.y + vecMulVec b.x a.y

theorem cmt_eq (a b : H k) : cmt a b = ⟨0, 0, pair a b⟩ := by
  apply H.ext
  · simp only [cmt, mul_def, inv_def]
    abel
  · simp only [cmt, mul_def, inv_def]
    abel
  · simp only [cmt, mul_def, inv_def, add_vecMulVec, vecMulVec_neg, neg_vecMulVec, pair]
    rw [← ZModModule.sub_eq_add (vecMulVec a.x b.y) (vecMulVec b.x a.y)]
    abel

theorem pc_eq (n : ℕ) (r s : ℕ → H k) :
    pc n r s = ⟨0, 0, ∑ i ∈ Finset.range n, pair (r i) (s i)⟩ := by
  induction n with
  | zero => simp [pc, one_def]
  | succ n ih =>
    have step : pc (n+1) r s = pc n r s * cmt (r n) (s n) := by
      simp [pc, List.range_succ]
    rw [step, ih, cmt_eq, Finset.sum_range_succ]
    simp [mul_def]

/-- The range of the sum is contained in the sum of the two ranges. -/
theorem rank_add_bound (A B : M k) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_bound (n : ℕ) (r s : ℕ → H k) :
    (∑ i ∈ Finset.range n, pair (r i) (s i)).rank ≤ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (rank_add_bound _ _).trans ?_
    have h : (pair (r n) (s n)).rank ≤ 1 + 1 :=
      (rank_add_bound _ _).trans (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))
    omega

def d (k : ℕ) : H k := ⟨0, 0, 1⟩

theorem too_short (n : ℕ) (r s : ℕ → H k) (hn : n < k) : pc n r s ≠ d k := by
  intro h
  rw [pc_eq] at h
  have hz := congrArg H.z h
  have hb := rank_bound n r s
  simp only [d] at hz
  rw [hz, rank_one, Fintype.card_fin] at hb
  omega

/-- Split the coordinate basis into two blocks and pair corresponding vectors. -/
theorem attain (k : ℕ) : ∃ r s : ℕ → H k, pc k r s = d k := by
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := Fintype.equivOfCardEq (by simp [two_mul])
  let u : Fin k → V k := fun i => Pi.single (e (.inl i)) 1
  let v : Fin k → V k := fun i => Pi.single (e (.inr i)) 1
  let r : ℕ → H k := fun j => if h : j < k then ⟨u ⟨j, h⟩, v ⟨j, h⟩, 0⟩ else 1
  let s : ℕ → H k := fun j => if h : j < k then ⟨v ⟨j, h⟩, u ⟨j, h⟩, 0⟩ else 1
  refine ⟨r, s, ?_⟩
  rw [pc_eq, ← Fin.sum_univ_eq_sum_range (fun i => pair (r i) (s i)) k]
  have hs := (e.sum_comp (fun i => Matrix.single i i (1 : ZMod 2))).trans Matrix.sum_single_one
  rw [Fintype.sum_sum_type] at hs
  apply H.ext
  · rfl
  · rfl
  · simp only [d, pair, r, s, Fin.isLt, dite_true, Fin.eta, u, v,
      ← Matrix.single_eq_single_vecMulVec_single, Finset.sum_add_distrib]
    exact hs

def actor (k : ℕ) (hk : 0 < k) : Actor k (H k) where
  π := proj
  onto a := ⟨⟨a.toAdd.1, a.toAdd.2, 0⟩, rfl⟩
  d := d k
  dn := by
    intro h
    have hz : (1 : M k) = 0 := congrArg H.z h
    have hr := congrArg Matrix.rank hz
    simp only [rank_one, rank_zero, Fintype.card_fin] at hr
    omega
  dk := rfl
  cent h hh a := by
    obtain ⟨hx, hy⟩ := ker_coords h hh
    simp [mul_def, hx, hy, add_comm]
  invol h hh := by
    obtain ⟨hx, hy⟩ := ker_coords h hh
    simp [mul_def, one_def, hx, hy, ZModModule.add_self]
  short := too_short
  full := attain k

end MatrixActor

theorem makeActor (k : ℕ) (hk : 0 < k) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H), Nonempty (Actor k H) :=
  ⟨MatrixActor.H k, inferInstance, inferInstance, ⟨MatrixActor.actor k hk⟩⟩

end K544

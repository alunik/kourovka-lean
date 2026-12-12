import K1618.Defs
import K1618.SeqTools

/-! Twisted groups of finitely supported sequences over the naturals or the integers. -/

noncomputable section
namespace K1618

variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {S : Stage Q A}

/-- At any one coordinate, only the tail strictly above it acts in the product. -/
structure Seq (D : Step S B) (ι : Type) where
  val : ι →₀ B

namespace Seq

variable {D : Step S B} {ι : Type}

def equiv (D : Step S B) (ι : Type) : Seq D ι ≃ (ι →₀ B) where
  toFun := Seq.val
  invFun := Seq.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[ext] theorem ext {a b : Seq D ι} (h : ∀ i, a.val i = b.val i) : a = b :=
  (equiv D ι).injective (Finsupp.ext h)

def single (D : Step S B) (j : ι) (b : B) : Seq D ι := ⟨Finsupp.single j b⟩

@[simp] theorem single_val (D : Step S B) (j : ι) (b : B) :
    (single D j b).val = Finsupp.single j b := rfl

instance : One (Seq D ι) := ⟨⟨0⟩⟩

@[simp] theorem one_val : (1 : Seq D ι).val = 0 := rfl

@[simp] theorem one_apply (i : ι) : (1 : Seq D ι).val i = 0 := rfl

@[simp] theorem single_zero (D : Step S B) (j : ι) :
    single D j (0 : B) = 1 := by ext; simp

variable [Semiring ι] [LinearOrder ι] [IsStrictOrderedRing ι]

private def cut (D : Step S B) (j : ι) (a : Seq D ι) : Q :=
  S.coord.symm (SeqTools.restrict D.f j a.val)

private theorem cut_apply (j : ι) (a : Seq D ι) (i : ℕ) :
    S.coord (cut D j a) i = D.f (a.val (j + (i : ι))) := by
  simp [cut]

private theorem drop_cut (j : ι) (a : Seq D ι) :
    S.drop (cut D j a) = cut D (j + 1) a := by
  apply S.coord.injective
  ext n
  rw [S.drop_apply, cut_apply, cut_apply, Nat.cast_add, Nat.cast_one]
  rw [add_comm (n : ι) 1, add_assoc]

instance : Mul (Seq D ι) :=
  ⟨fun a b => ⟨a.val + SeqTools.act (fun i => D.act (cut D (i+1) a)) b.val⟩⟩

private theorem mul_cut (a b : Seq D ι) (i : ι) :
    (a * b).val i = a.val i + D.act (cut D (i+1) a) (b.val i) := rfl

private theorem cut_mul (j : ι) (a b : Seq D ι) :
    cut D j (a*b) = cut D j a * cut D j b := by
  apply S.coord.injective
  ext n
  induction n generalizing j with
  | zero =>
    rw [S.mul_zero, drop_cut, cut_apply, cut_apply, cut_apply, Nat.cast_zero, add_zero,
      mul_cut, map_add, D.equiv]
  | succ n ih =>
    rw [← S.drop_apply, ← S.drop_apply, map_mul, drop_cut, drop_cut, drop_cut]
    exact ih (j+1)

instance : Inv (Seq D ι) :=
  ⟨fun a => ⟨SeqTools.act (fun i => (D.act (cut D (i+1) a)).symm) (-a.val)⟩⟩

private theorem inv_cut (a : Seq D ι) (i : ι) :
    (a⁻¹).val i = (D.act (cut D (i+1) a)).symm (-(a.val i)) := rfl

instance : Group (Seq D ι) := Group.ofRightAxioms
  (by
    intro a b c
    ext i
    simp only [mul_cut, cut_mul, D.act_mul, map_add, add_assoc])
  (by
    intro a
    ext i
    simp only [mul_cut, one_apply, map_zero, add_zero])
  (by
    intro a
    ext i
    rw [mul_cut, inv_cut, AddEquiv.apply_symm_apply, add_neg_cancel, one_apply])

/-- Project the tail beginning at j, with j reindexed to zero. -/
def tail (D : Step S B) (j : ι) : Seq D ι →* Q where
  toFun := cut D j
  map_one' := by
    apply S.coord.injective
    ext i
    rw [cut_apply, one_apply, map_zero, S.coord_one]
    rfl
  map_mul' := cut_mul j

@[simp] theorem tail_apply (j : ι) (a : Seq D ι) (i : ℕ) :
    S.coord (tail D j a) i = D.f (a.val (j + (i : ι))) := cut_apply _ _ _

theorem drop_tail (j : ι) (a : Seq D ι) :
    S.drop (tail D j a) = tail D (j+1) a := drop_cut _ _

theorem mul_apply (a b : Seq D ι) (i : ι) :
    (a*b).val i = a.val i + D.act (tail D (i+1) a) (b.val i) := rfl

theorem inv_apply (a : Seq D ι) (i : ι) :
    (a⁻¹).val i = (D.act (tail D (i+1) a)).symm (-(a.val i)) := rfl

theorem upper (D : Step S B) (ι : Type) [Semiring ι] [LinearOrder ι] [IsStrictOrderedRing ι]
    {m : ℕ} (h : Subgroup.derivedSeries Q m = ⊥) :
    Subgroup.derivedSeries (Seq D ι) (m+1) = ⊥ := by
  have hk (a : Seq D ι) (ha : a ∈ Subgroup.derivedSeries (Seq D ι) m) (j : ι) :
      tail D j a = 1 := by
    have e := Subgroup.map_derivedSeries_le_derivedSeries (tail D j) m
      (show tail D j a ∈ (Subgroup.derivedSeries (Seq D ι) m).map (tail D j) from
        ⟨a, ha, rfl⟩)
    rwa [h, Subgroup.mem_bot] at e
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro a ha b hb
  ext i
  rw [mul_apply, mul_apply, hk a ha, hk b hb, D.act_one, D.act_one, add_comm]

end Seq
end K1618

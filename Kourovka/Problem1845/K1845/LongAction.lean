import K1845.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Conjugation on a normal elementary abelian section. -/

noncomputable section
namespace K1845.Long
open Subgroup
open scoped commutatorElement IsMulCommutative

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

private theorem pow_sub_one {A : Type*} [AddCommGroup A] (e : AddMonoid.End A)
    (hA : ∀ x : A, p • x = 0) :
    (e - 1)^p = e^p - 1 := by
  rcases subsingleton_or_nontrivial (AddMonoid.End A) with ht | ht
  · exact Subsingleton.elim _ _
  have : CharP (AddMonoid.End A) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    exact AddMonoidHom.ext fun x => hA x
  rw [sub_pow_char_of_commute p (Commute.one_right e), one_pow]

def bracketIter (g z : G) : ℕ → G
  | 0 => z
  | n+1 => ⁅g, bracketIter g z n⁆

theorem map_bracketIter {T : Type*} [Group T] (π : G →* T) (g z : G) (n : ℕ) :
    π (bracketIter g z n) = bracketIter (π g) (π z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bracketIter, map_commutatorElement, ih, bracketIter]

/-- In a normal elementary abelian subgroup, iterated commutation with g
exactly p times equals commutation with its p-th power. -/
theorem bracketIter_pow (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    (hp : ∀ x : H, x^p = 1) (g : G) (z : H) :
    bracketIter g (z : G) p = ⁅g^p, (z : G)⁆ := by
  let e : AddMonoid.End (Additive H) :=
    MonoidHom.toAdditive (MulAut.conjNormal g : MulAut H).toMonoidHom
  let v : Additive H := Additive.ofMul z
  have hA (x : Additive H) : p • x = 0 := congrArg Additive.ofMul (hp x.toMul)
  have diff_apply (f : AddMonoid.End (Additive H)) (w : Additive H) :
      (((f - 1) w).toMul : G) = ((f w).toMul : G) * (w.toMul : G)⁻¹ := by
    change ((f w - w).toMul : G) = _
    rw [sub_eq_add_neg]
    rfl
  have h₁ (n : ℕ) :
      ((((e-1)^n) v).toMul : G) = bracketIter g (z : G) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', bracketIter, ← ih]
      change (((e - 1) (((e - 1)^n) v)).toMul : G) = _
      rw [diff_apply]
      rfl
  have h₂ (n : ℕ) :
      (((e^n) v).toMul : G) = g^n * (z : G) * (g^n)⁻¹ := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [pow_succ']
      change g * (((e^n) v).toMul : G) * g⁻¹ = _
      rw [ih, pow_succ', mul_inv_rev]
      simp only [mul_assoc]
  rw [← h₁, pow_sub_one e hA, diff_apply]
  change (((e^p) v).toMul : G) * (z : G)⁻¹ = _
  rw [h₂, commutatorElement_def]

/-- Act on the image of A modulo R, where a nontrivial iterated
commutator rules out exponent p. -/
theorem bracketIter_mem (A R : Subgroup G) [A.Normal] [R.Normal]
    (hA : ⁅A,A⁆ ≤ R) (hp : ∀ x ∈ A, x^p ∈ R)
    {g z : G} (hz : z ∈ A) (hg : ⁅g^p,z⁆ ∈ R) : bracketIter g z p ∈ R := by
  let π := QuotientGroup.mk' R
  let H := A.map π
  have hπ (x : G) : π x = 1 ↔ x ∈ R := QuotientGroup.eq_one_iff x
  have : H.Normal := Normal.map (inferInstance : A.Normal) π (QuotientGroup.mk'_surjective R)
  have : IsMulCommutative H := by
    apply commutator_self_eq_bot_iff.mp
    rw [eq_bot_iff, commutator_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [mem_bot, ← map_commutatorElement]
    exact (hπ _).mpr (hA (commutator_mem_commutator hx hy))
  have he (x : H) : x^p = 1 := by
    apply Subtype.ext
    obtain ⟨y, hy, hxy⟩ := x.property
    change (x : G ⧸ R)^p = 1
    rw [← hxy, ← map_pow]
    exact (hπ _).mpr (hp y hy)
  let w : H := ⟨π z, ⟨z, hz, rfl⟩⟩
  apply (hπ _).mp
  rw [map_bracketIter]
  change bracketIter (π g) (w : G ⧸ R) p = 1
  rw [bracketIter_pow H he (π g) w]
  change ⁅(π g)^p, π z⁆ = 1
  rw [← map_pow, ← map_commutatorElement]
  exact (hπ _).mpr hg

end K1845.Long

import Amberg.Concrete
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index

/-! The coset obstruction to metabelian subgroups of finite index. -/

noncomputable section
namespace Amberg

open scoped commutatorElement

section Cosets
variable {M E : Type*} [Group M] [AddCommGroup E]

private lemma difference_mem (H : Subgroup M) (f : E → M)
    (hf : ∀ a b, f (a + b) = f a * f b) (a b : E)
    (he : (f b : M ⧸ H) = (f a : M ⧸ H)) : f (a - b) ∈ H := by
  have h := QuotientGroup.eq.mp he
  have hdiff : (f b)⁻¹ * f a = f (a - b) := by
    rw [inv_mul_eq_iff_eq_mul, ← hf, add_comm, sub_add_cancel]
  rwa [hdiff] at h

/-- Coincidence in the three coset spaces forces simultaneous membership.
No normality of the finite-index subgroup is needed. -/
private lemma same_colour (H : Subgroup M) (hf : H.FiniteIndex)
    (e : ℕ → E) (x y z : E → M)
    (hx : ∀ a b, x (a + b) = x a * x b)
    (hy : ∀ a b, y (a + b) = y a * y b)
    (hz : ∀ a b, z (a + b) = z a * z b) :
    ∃ i j, i ≠ j ∧ x (e i - e j) ∈ H ∧ y (e i - e j) ∈ H ∧ z (e i - e j) ∈ H := by
  let colour : ℕ → (M ⧸ H) × (M ⧸ H) × (M ⧸ H) :=
    fun i => (x (e i), y (e i), z (e i))
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite colour
  simp only [colour, Prod.mk.injEq] at he
  exact ⟨i, j, hne, difference_mem H x hx _ _ he.1.symm,
    difference_mem H y hy _ _ he.2.1.symm, difference_mem H z hz _ _ he.2.2.symm⟩

private lemma derived_commute (H : Subgroup M)
    (hc : IsMulCommutative (_root_.commutator H)) {x y z : M}
    (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) :
    ⁅x, y⁆ * ⁅x, z⁆ = ⁅x, z⁆ * ⁅x, y⁆ := by
  let a : H := ⟨x, hx⟩
  let d (b : H) : _root_.commutator H :=
    ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩
  exact congrArg (fun g : _root_.commutator H => (g.val : M))
    (isMulCommutative_iff.mp hc (d ⟨y, hy⟩) (d ⟨z, hz⟩))

end Cosets

private def liftU (u : U) : G := ⟨1, 0, u⟩
private def liftV (v : V) : G := ⟨1, v, 0⟩
private def liftW (w : W) : G := ⟨w, 0, 0⟩

private lemma liftU_add (a b : U) : liftU (a + b) = liftU a * liftU b := by
  apply ExtG.ext <;> simp [liftU, X_one, Y_one]

private lemma liftV_add (a b : V) : liftV (a + b) = liftV a * liftV b := by
  apply ExtG.ext <;> simp [liftV, X_one, Y_one]

private lemma mixed (u : U) (v : V) :
    ⁅liftU u, liftV v⁆ = liftW (K u v) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply ExtG.ext <;> simp [liftU, liftV, liftW, X_one, Y_one, Y_zero]

private lemma kernel_pairing (a b : W) (h : liftW a * liftW b = liftW b * liftW a) :
    Ω a.a a.b b.a b.b = 0 := by
  apply (W.commute_iff a b).mp
  simpa [liftW, X_zero, Y_zero] using congrArg (fun g : G => g.w) h

/-- Every subgroup of finite index contains two noncommuting commutators
of its own elements, obtained from one difference of basis vectors. -/
theorem obstruction (H : Subgroup G) (hf : H.FiniteIndex) :
    ¬ IsMulCommutative (_root_.commutator H) := by
  intro hc
  obtain ⟨i, j, hij, hx, hy, hz⟩ := same_colour H hf
    (fun i => Finsupp.single i (1 : F)) liftU
    (fun u => liftV (0, u)) (fun u => liftV (u, 0)) liftU_add
    (fun a b => by rw [← liftV_add]; simp)
    (fun a b => by rw [← liftV_add]; simp)
  have he := derived_commute H hc hx hy hz
  rw [mixed, mixed] at he
  apply basis_pair i j hij
  simpa only [K, Ω_diag] using kernel_pairing _ _ he

end Amberg

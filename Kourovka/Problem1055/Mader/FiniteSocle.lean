import Mader.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false
universe u
namespace Mader

open Filter

variable {A : Type u} [AddCommGroup A] {p : ℕ}

/-- A fully invariant subgroup with finite p-socle vanishes if the socle
is slender. The argument does not require the subgroup to be divisible. -/
theorem finite_socle (hp : p.Prime) (ha : Primary p A) (hs : SocleSlender p A)
    (D : AddSubgroup A) (hD : ∀ g : Op A, ∀ a ∈ D, g a ∈ D)
    (hf : Set.Finite {a : A | a ∈ D ∧ p • a = 0}) :
    ∀ a ∈ D, a = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have socle_zero (d : A) (hd : d ∈ D) (hpd : p • d = 0) : d = 0 := by
    have vals (x : Seq A) :
        ∃ a ∈ {a : A | a ∈ D ∧ p • a = 0}, ∀ᶠ i in hyperfilter ℕ, x i d = a := by
      apply (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ)
        (P := fun a i => x i d = a) hf).mp
      apply Eventually.of_forall
      intro i
      refine ⟨x i d, ⟨hD (x i) d hd, ?_⟩, rfl⟩
      rw [← map_nsmul, hpd, map_zero]
    let v : Seq A → A := fun x => (vals x).choose
    have he (x : Seq A) : ∀ᶠ i in hyperfilter ℕ, x i d = v x :=
      (vals x).choose_spec.2
    have unique (x : Seq A) (a : A) (h : ∀ᶠ i in hyperfilter ℕ, x i d = a) :
        v x = a := by
      obtain ⟨i, hi, hi'⟩ := ((he x).and h).exists
      exact hi.symm.trans hi'
    let h : Map A :=
      { toFun := v
        map_zero' := by
          apply unique
          exact Eventually.of_forall fun _ => rfl
        map_add' := by
          intro x y
          apply unique
          exact ((he x).and (he y)).mono fun _ hi => congrArg₂ (· + ·) hi.1 hi.2 }
    have heq : Equivariant h := by
      intro g x
      apply unique
      exact (he x).mono fun _ hi => congrArg g hi
    have hkill : ∀ x, p • h x = 0 := fun x => (vals x).choose_spec.1.2
    obtain ⟨n, hn⟩ := hs h heq hkill
    let t : Seq A := fun i => if i < n then 0 else AddMonoidHom.id A
    have ht : Tail n t := fun _ hi => ite_eq_left hi
    have ht' : v t = d := by
      apply unique
      apply ((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono
      intro i hi
      simp only [t, ite_eq_right (not_lt_of_ge hi), AddMonoidHom.id_apply]
    exact ht'.symm.trans (hn t ht)
  intro a hmem
  obtain ⟨n, hn⟩ := ha a
  induction n generalizing a with
  | zero => simpa only [pow_zero, one_smul] using hn
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    exact socle_zero a hmem (ih (p • a) (D.nsmul_mem hmem p) hn)

end Mader

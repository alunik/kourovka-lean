import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring
import Rychkov.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section

namespace Rychkov

universe u v
variable {A : Type v} [AddCommGroup A]

/-- The differences of sequences starting at zero. -/
def differences (A : Type v) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {x | ∃ b : ℕ → A, Recurs x b ∧ b 0 = 0}
  zero_mem' := ⟨0, by intro n; simp, rfl⟩
  add_mem' := by
    rintro x y ⟨a, ha, ha0⟩ ⟨b, hb, hb0⟩
    refine ⟨a + b, ?_, by simp [ha0, hb0]⟩
    intro n
    simp only [Pi.add_apply, ha n, hb n, smul_add]
    abel
  neg_mem' := by
    rintro x ⟨a, ha, ha0⟩
    refine ⟨-a, ?_, by simp [ha0]⟩
    intro n
    simp only [Pi.neg_apply, ha n, smul_neg, neg_add]

abbrev Hull (A : Type v) [AddCommGroup A] := (ℕ → A) ⧸ differences A

def cls (A : Type v) [AddCommGroup A] : (ℕ → A) →+ Hull A :=
  QuotientAddGroup.mk' (differences A)

def headTerm (A : Type v) [AddCommGroup A] : A →+ (ℕ → A) where
  toFun a n := if n = 0 then a else 0
  map_zero' := by ext; simp
  map_add' := by intro a b; ext n; by_cases hn : n = 0 <;> simp [hn]

def eta (A : Type v) [AddCommGroup A] : A →+ Hull A :=
  (cls A).comp (headTerm A)

theorem class_eq (x : ℕ → A) (a : A) :
    cls A x = eta A a ↔ ∃ y : ℕ → A, Recurs x y ∧ y 0 = a := by
  change cls A x = cls A (headTerm A a) ↔ _
  rw [← sub_eq_zero, ← map_sub]
  have hc : ∀ z : ℕ → A, cls A z = 0 ↔ z ∈ differences A :=
    fun z => QuotientAddGroup.eq_zero_iff z
  rw [hc]
  constructor
  · rintro ⟨b, hb, hb0⟩
    refine ⟨b + headTerm A a, ?_, by simp [headTerm, hb0]⟩
    intro n
    rw [Pi.add_apply, Pi.add_apply, hb n, Pi.sub_apply]
    simp only [headTerm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.succ_ne_zero,
      ite_false, add_zero]
    abel
  · rintro ⟨y, hy, hy0⟩
    refine ⟨y - headTerm A a, ?_, by simp [headTerm, hy0]⟩
    intro n
    simp only [Pi.sub_apply, hy n, headTerm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Nat.succ_ne_zero, ite_false, sub_zero]
    abel

theorem eta_ker (a : A) :
    a ∈ (eta A).ker ↔ ∃ y : ℕ → A, Recurs 0 y ∧ y 0 = a := by
  rw [← class_eq, map_zero, AddMonoidHom.mem_ker, eq_comm]

private theorem thread_shift {y : ℕ → A} (hy : Recurs 0 y) (i : ℕ) :
    ∃ z : ℕ → A, Recurs 0 z ∧ z 0 = y i := by
  have step : ∀ (a : A), (∃ j k : ℕ, a = k • y j) →
      ∀ n : ℕ, ∃ b : A, (∃ j k : ℕ, b = k • y j) ∧ a = (n+2) • b := by
    rintro a ⟨j, k, rfl⟩ n
    have aux : ∀ l : ℕ, ∃ t : ℕ, y j = t • y (j+l) := by
      intro l
      induction l with
      | zero => exact ⟨1, by simp⟩
      | succ l ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨t * (j+l+2), ?_⟩
        rw [ht, mul_smul]
        exact congrArg (t • ·) (by simpa [Nat.add_assoc] using hy (j+l))
    obtain ⟨t, ht⟩ := aux ((j+1)*n + j)
    let l := (j+1)*n + j
    let m := j+l
    have div : n+2 ∣ m+2 := by
      refine ⟨j+1, ?_⟩
      dsimp [m,l]
      ring
    obtain ⟨q, hq⟩ := div
    have ht' : y j = t • y m := ht
    refine ⟨(k*t*q) • y (m+1), ⟨m+1, k*t*q, rfl⟩, ?_⟩
    have hyy : y m = (m+2) • y (m+1) := by simpa using hy m
    calc
      k • y j = (k*t*(m+2)) • y (m+1) := by rw [ht', hyy, mul_smul, mul_smul]
      _ = _ := by rw [hq, ← mul_smul]; congr 1; ring
  let W := {a : A // ∃ j k : ℕ, a = k • y j}
  choose f hf using (fun (a : W) n => show ∃ b : W, a.val = (n+2) • b.val from by
    obtain ⟨b,hb,e⟩ := step a.val a.property n
    exact ⟨⟨b,hb⟩,e⟩)
  let z : ℕ → W := Nat.rec ⟨y i, i, 1, by simp⟩ (fun n a => f a n)
  exact ⟨fun n => (z n).val, fun n => by simpa using hf (z n) n, rfl⟩

theorem ker_root (A : Type v) [AddCommGroup A] : RootClosed (eta A).ker := by
  intro n hn a
  obtain ⟨y,hy,h0⟩ := (eta_ker _).mp a.property
  have aux : ∀ i, ∃ t : ℕ, y 0 = t • y i := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨t * (i+2), by rw [mul_smul, ht]; exact congrArg (t • ·) (by simpa using hy i)⟩
  cases n with
  | zero => contradiction
  | succ n =>
    cases n with
    | zero => exact ⟨a, one_smul ℕ a⟩
    | succ n =>
      obtain ⟨t,ht⟩ := aux n
      have hmem : y (n+1) ∈ (eta A).ker := (eta_ker _).mpr (thread_shift hy _)
      refine ⟨t • (⟨y (n+1),hmem⟩ : (eta A).ker), Subtype.ext ?_⟩
      change (n+2) • (t • y (n+1)) = a.val
      rw [smul_comm, ← h0, ht]
      exact congrArg (t • ·) (by simpa using (hy n).symm)

end Rychkov

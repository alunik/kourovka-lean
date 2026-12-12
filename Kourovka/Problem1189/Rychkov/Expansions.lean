import Rychkov.Integers
import Rychkov.Threads

set_option autoImplicit false
noncomputable section

namespace Rychkov

universe u v
variable {I : Type u} {A : Type v} [AddCommGroup A]

/-- Coherent differences of two bounded-digit expansions with the same
initial point stay bounded at every level, even if neither tail does. -/
private theorem bounded_tails {w : ℕ → bounded I} {t : ℕ → I → ℤ}
    (ht : Recurs (fun n => (w n : I → ℤ)) t) (h0 : t 0 = 0) :
    ∀ n, t n ∈ bounded I := by
  intro n
  induction n with
  | zero => rw [h0]; exact (bounded I).zero_mem
  | succ n ih =>
    have hf : (Set.range (t n - (w n : I → ℤ))).Finite :=
      (bounded I).sub_mem ih (w n).property
    rw [ht n, add_sub_cancel_left] at hf
    change (Set.range (t (n+1))).Finite
    apply Set.Finite.of_finite_image (f := fun z : ℤ => (n+2) • z)
    · exact hf.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩)
    · intro x _ y _ e
      simp only [nsmul_eq_mul] at e
      exact mul_left_cancel₀ (by omega : ((n+2 : ℕ) : ℤ) ≠ 0) e

variable (m : bounded I →+ A)

private theorem zero_class {w : ℕ → bounded I} {t : ℕ → I → ℤ}
    (ht : Recurs (fun n => (w n : I → ℤ)) t) (h0 : t 0 = 0) :
    cls A (m ∘ w) = 0 := by
  have hb := bounded_tails ht h0
  rw [← map_zero (eta A), class_eq]
  refine ⟨fun n => m ⟨t n, hb n⟩, ?_, ?_⟩
  · intro n
    simp only [Function.comp_apply, ← map_nsmul, ← map_add]
    exact congrArg m (Subtype.ext (ht n))
  · exact (congrArg m (show (⟨t 0, hb 0⟩ : bounded I) = 0 from Subtype.ext h0)).trans
      (map_zero m)

private theorem same_class {w v : ℕ → bounded I} {t s : ℕ → I → ℤ}
    (ht : Recurs (fun n => (w n : I → ℤ)) t) (hs : Recurs (fun n => (v n : I → ℤ)) s)
    (h : t 0 = s 0) : cls A (m ∘ w) = cls A (m ∘ v) := by
  rw [← sub_eq_zero, ← map_sub, show m ∘ w - m ∘ v = m ∘ (w - v) by ext; simp]
  apply zero_class m (t := t - s) _ (sub_eq_zero.mpr h)
  intro n
  simp only [Pi.sub_apply, ht n, hs n, smul_sub, AddSubgroup.coe_sub]
  abel

/-- Subgroup of the sequence quotient generated as the actual set of
classes of admissible sequences, with no restrictions on the parameter m. -/
def series : AddSubgroup (Hull A) where
  carrier := {a | ∃ w : ℕ → bounded I, Admissible w ∧ cls A (m ∘ w) = a}
  zero_mem' := by
    refine ⟨0, fun _ => ⟨0, fun _ _ => rfl⟩, ?_⟩
    rw [show m ∘ (0 : ℕ → bounded I) = 0 by ext; simp, map_zero]
  add_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨w + v, ?_, ?_⟩
    · intro i
      obtain ⟨j,hj⟩ := hw i
      obtain ⟨k,hk⟩ := hv i
      refine ⟨max j k, fun n hn => ?_⟩
      change (w n : I → ℤ) i + (v n : I → ℤ) i = 0
      rw [hj n (le_of_max_le_left hn), hk n (le_of_max_le_right hn), zero_add]
    · rw [show m ∘ (w + v) = m ∘ w + m ∘ v by ext; simp, map_add]
  neg_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨-w, ?_, ?_⟩
    · intro i
      obtain ⟨j,hj⟩ := hw i
      exact ⟨j, fun n hn => show -(w n : I → ℤ) i = 0 by rw [hj n hn, neg_zero]⟩
    · rw [show m ∘ (-w) = -(m ∘ w) by ext; simp, map_neg]

theorem series_image :
    ∃ f : (I → ℤ) →+ series m, Function.Surjective f := by
  have ex : ∀ x : I → ℤ, ∃ (w : ℕ → bounded I) (t : ℕ → I → ℤ),
      Admissible w ∧ Recurs (fun n => (w n : I → ℤ)) t ∧ t 0 = x := by
    intro x
    obtain ⟨w,hw,t,ht,h0⟩ := expand x
    exact ⟨w,t,hw,ht,h0⟩
  choose w t h using ex
  let f : (I → ℤ) →+ series m := {
    toFun x := ⟨cls A (m ∘ w x), w x, (h x).1, rfl⟩
    map_zero' := Subtype.ext (zero_class m (h 0).2.1 (h 0).2.2)
    map_add' := by
      intro x y
      apply Subtype.ext
      change cls A (m ∘ w (x + y)) = cls A (m ∘ w x) + cls A (m ∘ w y)
      rw [← map_add, show m ∘ w x + m ∘ w y = m ∘ (w x + w y) by ext; simp]
      apply same_class m (h (x + y)).2.1 (s := t x + t y)
      · intro n
        simp only [Pi.add_apply, (h x).2.1 n, (h y).2.1 n, smul_add, AddSubgroup.coe_add]
        abel
      · simp only [Pi.add_apply, (h (x+y)).2.2, (h x).2.2, (h y).2.2] }
  refine ⟨f, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨v, hv, he⟩ := ha
  obtain ⟨s,hs⟩ := evaluate v hv
  exact ⟨s 0, Subtype.ext ((same_class m (h (s 0)).2.1 hs (h (s 0)).2.2).trans he)⟩

theorem test_iff_series : Test m ↔ series m = (eta A).range := by
  constructor
  · rintro ⟨hc, ho⟩
    apply le_antisymm
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨y,hy⟩ := hc w hw
      exact ⟨y 0, ((class_eq _ _).mpr ⟨y,hy,rfl⟩).symm⟩
    · rintro _ ⟨a,rfl⟩
      obtain ⟨w,hw,y,hy,h0⟩ := ho a
      exact ⟨w,hw,(class_eq _ _).mpr ⟨y,hy,h0⟩⟩
  · intro e
    constructor
    · intro w hw
      have ha : cls A (m ∘ w) ∈ (eta A).range := e ▸
        (show cls A (m ∘ w) ∈ series m from ⟨w,hw,rfl⟩)
      obtain ⟨a,ha⟩ := ha
      obtain ⟨y,hy,_⟩ := (class_eq _ _).mp ha.symm
      exact ⟨y,hy⟩
    · intro a
      have ha : eta A a ∈ series m := by rw [e]; exact ⟨a,rfl⟩
      obtain ⟨w,hw,he⟩ := ha
      exact ⟨w,hw,(class_eq _ _).mp he⟩

end Rychkov

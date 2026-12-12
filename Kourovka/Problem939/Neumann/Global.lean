import Neumann.RowBasic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Set

/-! Row tests on a countably infinite set, and the subgroup preserving them. -/
namespace Neumann

open Set Filter
variable {Ω α : Type} (e : ℕ × ℕ ≃ Ω) (U : Ultrafilter ℕ)

def row (A : Set Ω) (t : ℕ) : Set ℕ := {i | e (t,i) ∈ A}

theorem row_compl (A : Set Ω) (t : ℕ) : row e Aᶜ t = (row e A t)ᶜ := rfl

def test (v : ℕ → ℕ) (A : Set Ω) : Prop := ∀ᶠ t in U, small (v t) (row e A t)

abbrev negligible (A : Set Ω) := test e U (fun _ => 0) A

theorem test_sub {v : ℕ → ℕ} {A B : Set Ω} (h : A ⊆ B) (hb : test e U v B) :
    test e U v A :=
  hb.mono fun _ ht => small_sub (fun _ hx => h hx) ht

theorem test_union {v : ℕ → ℕ} {A B : Set Ω} (ha : test e U v A) (hb : test e U v B) :
    test e U v (A ∪ B) :=
  (ha.and hb).mono fun _ ht => small_union ht.1 ht.2

theorem test_mono {v w : ℕ → ℕ} (h : ∀ᶠ t in U, v t ≤ w t) {A : Set Ω}
    (ha : test e U v A) : test e U w A :=
  (h.and ha).mono fun _ ht => small_mono ht.1 ht.2

theorem test_of_negligible (v : ℕ → ℕ) {A : Set Ω} (ha : negligible e U A) : test e U v A :=
  test_mono e U (Eventually.of_forall fun _ => Nat.zero_le _) ha

theorem negligible_of_finite {A : Set Ω} (ha : A.Finite) : negligible e U A := by
  apply Eventually.of_forall
  intro t
  rw [small_zero]
  exact ha.preimage (show InjOn (fun i : ℕ => e (t,i)) (row e A t) from
    fun _ _ _ _ h => (Prod.mk.inj (e.injective h)).2)

theorem tall (hu : ∀ i : ℕ, ∀ᶠ t in U, t ≠ i) (A : Set Ω) (ha : A.Infinite) :
    ∃ S ⊆ A, S.Infinite ∧ negligible e U S := by
  by_cases h : ∀ i, (row e A i).Finite
  · exact ⟨A, Subset.rfl, ha, Eventually.of_forall fun i => (small_zero _).mpr (h i)⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  let u := fun j : ℕ => e (i,j)
  have hinj : Function.Injective u := fun _ _ eq => (Prod.mk.inj (e.injective eq)).2
  refine ⟨u '' row e A i, ?_, (Set.infinite_image_iff hinj.injOn).mpr hi, ?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact hj
  · apply (hu i).mono
    intro t ht
    apply small_sub _ (small_empty 0)
    rintro j ⟨k, _, heq⟩
    exact (ht (Prod.mk.inj (e.injective heq.symm)).1).elim

def preserves (K : Set Ω → Prop) : Subgroup (Equiv.Perm Ω) where
  carrier := {p | ∀ A : Set Ω, K (p '' A) ↔ K A}
  one_mem' := by
    intro A
    change K (id '' A) ↔ K A
    rw [image_id]
  mul_mem' := by
    intro p q hp hq A
    change K ((fun x => p (q x)) '' A) ↔ K A
    rw [← image_image p q A]
    exact (hp _).trans (hq _)
  inv_mem' := by
    intro p hp A
    have h := hp (p.symm '' A)
    rw [Equiv.image_symm_image] at h
    exact h.symm

variable (f : α → ℕ → ℕ)

def stabilizers : Subgroup (Equiv.Perm Ω) :=
  preserves (negligible e U) ⊓ ⨅ a, preserves (test e U (f a))

theorem mem_stabilizers (p : Equiv.Perm Ω) :
    p ∈ stabilizers e U f ↔
    (∀ A, negligible e U (p '' A) ↔ negligible e U A) ∧
    ∀ a A, test e U (f a) (p '' A) ↔ test e U (f a) A := by
  rw [stabilizers, Subgroup.mem_inf, Subgroup.mem_iInf]
  rfl

theorem test_image (p : Equiv.Perm Ω) (hp : negligible e U {x | p x ≠ x}) (v : ℕ → ℕ)
    (A : Set Ω) : test e U v (p '' A) ↔ test e U v A := by
  have hs := test_of_negligible e U v hp
  constructor
  · intro h
    apply test_sub e U _ (test_union e U h hs)
    intro x hx
    by_cases heq : p x = x
    · exact Or.inl ⟨x,hx,heq⟩
    · exact Or.inr heq
  · intro h
    apply test_sub e U _ (test_union e U h hs)
    rintro _ ⟨x,hx,rfl⟩
    by_cases heq : p x = x
    · exact Or.inl (heq.symm ▸ hx : p x ∈ A)
    · exact Or.inr (fun hfix => heq (p.injective hfix))

theorem supported (p : Equiv.Perm Ω) (hp : negligible e U {x | p x ≠ x}) :
    p ∈ stabilizers e U f :=
  (mem_stabilizers e U f p).mpr ⟨test_image e U p hp _, fun _ => test_image e U p hp _⟩

theorem separate [LinearOrder α] (hf : ∀ a c, a < c → ∀ᶠ t in U, f a t < f c t)
    (a : α) : ∃ X, ¬ test e U (f a) X ∧ ∀ c, a < c → test e U (f c) X := by
  choose D hn hy using gap
  let X : Set Ω := {x | (e.symm x).2 ∈ D (f a (e.symm x).1)}
  have hx (t : ℕ) : row e X t = D (f a t) := by
    ext i
    simp [row, X]
  refine ⟨X, ?_, ?_⟩
  · intro h
    obtain ⟨t, ht⟩ := h.exists
    rw [hx] at ht
    exact hn _ ht
  · intro c hac
    apply (hf a c hac).mono
    intro t ht
    rw [hx]
    exact small_mono ht (hy _)

end Neumann

import Tolstykh.InterpAux
import Tolstykh.BigChoice

set_option autoImplicit false
noncomputable section
open FreeGroup (of)
open Function

namespace Tolstykh
universe u
namespace Interp
variable {X : Type u} [Infinite X]

/-- Retain finitely many prescribed letters and omit a fresh one. -/
private theorem shrink (i : X ↪ ℕ) (S : Finset X) :
    ∃ (e : X ↪ X) (x : X), x ∉ S ∧ x ∉ Set.range e ∧ ∀ y ∈ S, e y = y := by
  classical
  let D := (S : Set X)ᶜ
  have : Infinite D := Set.infinite_coe_iff.mpr S.finite_toSet.infinite_compl
  let a := Infinite.natEmbedding D
  let b : ℕ → X := fun n => (a n).val
  have hb (n : ℕ) : b n ∉ S := (a n).property
  have hi : Injective b := fun _ _ h => a.injective (Subtype.ext h)
  let u : X → X := fun y => if y ∈ S then y else b (i y + 1)
  have hu : Injective u := by
    intro x y h
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [u, hx, hy, ite_true, ite_false] at h
    · exact h
    · exact (hb _ (h ▸ hx)).elim
    · exact (hb _ (h.symm ▸ hy)).elim
    · exact i.injective (Nat.succ.inj (hi h))
  refine ⟨⟨u, hu⟩, b 0, hb 0, ?_, ?_⟩
  · rintro ⟨x, he⟩
    change u x = b 0 at he
    by_cases hx : x ∈ S
    · rw [show u x = x by simp [u, hx]] at he
      exact hb 0 (he ▸ hx)
    · rw [show u x = b (i x + 1) by simp [u, hx]] at he
      exact Nat.succ_ne_zero _ (hi he)
  · intro y hy
    change u y = y
    simp [u, hy]

/-- An extension of any finite list of values may agree on one new letter
with an independently specified automorphism. -/
private theorem extend (i : X ↪ ℕ) (S : Finset X) (g f : AutF X) :
    ∃ (k : AutF X) (a : X), a ∉ S ∧ k (of a) = f (of a) ∧
      ∀ y ∈ S, k (of y) = g (of y) := by
  classical
  let h := f⁻¹ * g
  let T := S ∪ S.biUnion (fun y => foot (h (of y)))
  obtain ⟨e, a, ha, hmiss, he⟩ := shrink i T
  have hS : S ⊆ T := fun y hy => Finset.mem_union_left _ hy
  refine ⟨f * compress e h, a, fun hy => ha (hS hy), ?_, ?_⟩
  · rw [MulAut.mul_apply, compress_fixed e h hmiss]
  · intro y hy
    have hfoot (z : X) (hz : z ∈ foot (h (of y))) : e z = z :=
      he z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))
    rw [MulAut.mul_apply, compress_agrees e h (he y (hS hy)) hfoot]
    simp [h]

private structure Stage (X : Type u) where
  g : AutF X
  s : Finset X

private def Extends (p q : Stage X) : Prop :=
  p.s ⊆ q.s ∧ ∀ y ∈ p.s, q.g (of y) = p.g (of y)

private def Next (f : AutF X) (x : X) (p q : Stage X) : Prop :=
  Extends p q ∧ x ∈ q.s ∧ foot (q.g⁻¹ (of x)) ⊆ q.s ∧
  (∃ a, a ∉ p.s ∧ a ∈ q.s ∧ q.g (of a) = of a) ∧
  (∃ b, b ∉ p.s ∧ b ∈ q.s ∧ q.g (of b) = f (of b))

private theorem next_exists (i : X ↪ ℕ) (f : AutF X) (x : X) (p : Stage X) :
    ∃ q : Stage X, Next f x p q := by
  classical
  obtain ⟨g, a, ha, hga, hg⟩ := extend i p.s p.g 1
  obtain ⟨k, b, hb, hkb, hk⟩ := extend i (insert a p.s) g f
  let T := insert a (insert b (insert x (p.s ∪ foot (k⁻¹ (of x)))))
  have hsub : p.s ⊆ T := by
    intro y hy
    simp [T, hy]
  have hfoot : foot (k⁻¹ (of x)) ⊆ T := by
    intro y hy
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)))
  refine ⟨⟨k, T⟩, ⟨hsub, ?_⟩, ?_, hfoot, ⟨a, ha, ?_, ?_⟩, ⟨b, ?_, ?_, hkb⟩⟩
  · intro y hy
    exact (hk y (Finset.mem_insert_of_mem hy)).trans (hg y hy)
  · simp [T]
  · simp [T]
  · exact (hk a (Finset.mem_insert_self ..)).trans hga
  · exact fun hy => hb (Finset.mem_insert_of_mem hy)
  · simp [T]

private theorem interpolating_chain (i : X ↪ ℕ) (f : AutF X) :
    ∃ p : ℕ → Stage X, ∀ n, Next f (invFun i n) (p n) (p (n+1)) := by
  let p : ℕ → Stage X := Nat.rec ⟨1, ∅⟩ (fun n s => (next_exists i f (invFun i n) s).choose)
  exact ⟨p, fun n => (next_exists i f (invFun i n) (p n)).choose_spec⟩

omit [Infinite X] in
private theorem chain_mono {p : ℕ → Stage X} (hp : ∀ n, Extends (p n) (p (n+1))) :
    ∀ {n m : ℕ}, n ≤ m → Extends (p n) (p m) := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨fun _ h => h, fun _ _ => rfl⟩
  | succ m _ ih =>
    exact ⟨ih.1.trans (hp m).1, fun x hx => ((hp m).2 x (ih.1 hx)).trans (ih.2 x hx)⟩

omit [Infinite X] in
/-- One fresh letter per stage supplies a full-sized fixed set. -/
private theorem large_of_fresh (i : X ↪ ℕ) (p : ℕ → Stage X) (g : AutF X)
    (hp : ∀ n, Extends (p n) (p (n+1)))
    (fresh : ∀ n, ∃ x, x ∉ (p n).s ∧ x ∈ (p (n+1)).s ∧ g (of x) = of x) :
    LargeFix g := by
  let a := fun n => (fresh n).choose
  have hinj : Injective a := by
    apply Injective.of_lt_imp_ne
    intro n m hnm h
    have hm : a n ∈ (p m).s :=
      (chain_mono hp (Nat.succ_le_of_lt hnm)).1 (fresh n).choose_spec.2.1
    rw [h] at hm
    exact (fresh m).choose_spec.1 hm
  refine ⟨⟨fun x => ⟨a (i x), (fresh (i x)).choose_spec.2.2⟩, ?_⟩⟩
  intro x y h
  exact i.injective (hinj (congrArg Subtype.val h))

theorem countable_case (hc : Countable X) (f : AutF X) :
    ∃ g : AutF X, LargeFix g ∧ LargeFix (g⁻¹ * f) := by
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat X
  let i : X ↪ ℕ := ⟨j, hj⟩
  obtain ⟨p, hp⟩ := interpolating_chain i f
  have hext (n : ℕ) : Extends (p n) (p (n+1)) := (hp n).1
  have at_letter (x : X) : Next f x (p (i x)) (p (i x+1)) := by
    simpa only [leftInverse_invFun i.injective x] using hp (i x)
  have hf (x : X) : ∃ w, ∃ N : ℕ, ∀ n ≥ N, (p n).g (of x) = w :=
    ⟨_, i x+1, fun _ hn => (chain_mono hext hn).2 x (at_letter x).2.1⟩
  have hi (x : X) : ∃ w, ∃ N : ℕ, ∀ n ≥ N, (p n).g⁻¹ (of x) = w := by
    let w := (p (i x+1)).g⁻¹ (of x)
    refine ⟨w, i x+1, fun n hn => ?_⟩
    have hw : (p n).g w = (p (i x+1)).g w :=
      foot_eq w (p n).g.toMonoidHom (p (i x+1)).g.toMonoidHom
        (fun y hy => (chain_mono hext hn).2 y ((at_letter x).2.2.1 hy))
    apply (p n).g.injective
    rw [hw]
    simp [w]
  obtain ⟨g, hg⟩ := aut_limit (fun n => (p n).g) hf hi
  have keep (n : ℕ) (x : X) (hx : x ∈ (p n).s) : g (of x) = (p n).g (of x) := by
    obtain ⟨m, hm⟩ := hg (of x)
    exact (hm (max m n) (le_max_left _ _)).symm.trans
      ((chain_mono hext (le_max_right m n)).2 x hx)
  refine ⟨g, large_of_fresh i p g hext ?_, large_of_fresh i p (g⁻¹ * f) hext ?_⟩
  · intro n
    obtain ⟨a, ha, ha', hga⟩ := (hp n).2.2.2.1
    exact ⟨a, ha, ha', (keep _ _ ha').trans hga⟩
  · intro n
    obtain ⟨b, hb, hb', hgb⟩ := (hp n).2.2.2.2
    refine ⟨b, hb, hb', ?_⟩
    rw [MulAut.mul_apply, ← hgb, ← keep _ _ hb', MulAut.inv_apply_self]

end Interp

/-- An automorphism can be interpolated with the identity on two sets
each of the full cardinality of the basis. -/
theorem interpolate {X : Type u} [Infinite X] (f : AutF X) :
    ∃ g : AutF X, LargeFix g ∧ LargeFix (g⁻¹ * f) := by
  classical
  by_cases h : Countable X
  · exact Interp.countable_case h f
  let S : X → Finset X := fun x => insert x (foot (f (of x)))
  obtain ⟨e, ⟨a⟩, ⟨b⟩⟩ := bigChoice h S
  let g := Interp.compress e f
  have hga (x : X) : g (of (a x).val) = of (a x).val :=
    Interp.compress_fixed e f (a x).property
  have hgb (x : X) : (g⁻¹ * f) (of (b x).val) = of (b x).val := by
    have hfix := (b x).property
    have heq : g (of (b x).val) = f (of (b x).val) :=
      Interp.compress_agrees e f (hfix _ (Finset.mem_insert_self ..))
        (fun y hy => hfix y (Finset.mem_insert_of_mem hy))
    rw [MulAut.mul_apply, ← heq, MulAut.inv_apply_self]
  refine ⟨g, ⟨⟨fun x => ⟨(a x).val, hga x⟩, ?_⟩⟩, ⟨⟨fun x => ⟨(b x).val, hgb x⟩, ?_⟩⟩⟩
  · intro x y hxy
    have hv := congrArg Subtype.val hxy
    exact a.injective (Subtype.ext hv)
  · intro x y hxy
    have hv := congrArg Subtype.val hxy
    exact b.injective (Subtype.ext hv)

end Tolstykh

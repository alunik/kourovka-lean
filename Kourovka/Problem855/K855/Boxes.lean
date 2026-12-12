import K855.BoxesAb
import K855.BoxesGrid

/-! Embeddings in the residual, including an auxiliary version for a finite quotient. -/
noncomputable section
namespace K855
universe u

namespace Boxes
open scoped Classical
variable {B D : QVar.{u}} {P X : Type u} [Group P] [Group X]

theorem from_boxes [Group.FG X] (hB : B P) {S T : Set P}
    (hs : S.Nonempty) (hst : Disjoint S T) (he : Same D X S T) :
    ∃ (Y : Type u) (_ : Group Y), B Y ∧ ∃ e : X →* (Y → X),
      Function.Injective e ∧ ∀ x, (⟨e x, 1⟩ : X ≀ᵣ Y) ∈ res D (X ≀ᵣ Y) := by
  obtain ⟨l, hn, hd, hb⟩ := balance X
  obtain ⟨Y, iY, K, e, hY, ⟨y, hy⟩, head, repr, comm⟩ := realize hB hs hst he l
  refine ⟨Y, iY, hY, e, ?_, ?_⟩
  · intro x z hxz
    have h := congrFun hxz y
    rw [head x y hy, head z y hy, hd] at h
    exact h
  · intro x
    apply mem_res.mpr
    intro H _ hD f
    change f (lamp (e x)) = 1
    rw [repr H hD f x]
    exact kill_of_commute (f.comp (diag K)) (comm hn H hD f) (hb x)

lemma same_of_res (t : P) (hr : t ∈ res D P) :
    Same D X ({1} : Set P) {t} := by
  intro H _ hD f x
  have he : (RegularWreathProduct.inl t : X ≀ᵣ P) * diag {1} x =
      diag {t} x * RegularWreathProduct.inl t := by
    ext z <;> simp [diag, inv_mul_eq_one, eq_comm]
  have ht : f (RegularWreathProduct.inl t) = 1 :=
    mem_res.mp hr H hD (f.comp RegularWreathProduct.inl)
  simpa only [map_mul, ht, one_mul, mul_one] using congrArg f he

end Boxes

/-- The residual of a suitable wreath product contains a copy of any finitely
generated group when the top class supplies one signed pattern. -/
theorem embed_res {D : QVar.{u}} {X : Type u} [Group X] [Group.FG X] (pat : Pattern D) :
    ∃ (Y : Type u) (_ : Group Y), D Y ∧ ∃ e : X →* (X ≀ᵣ Y),
      Function.Injective e ∧ ∀ x, e x ∈ res D (X ≀ᵣ Y) := by
  obtain ⟨P, iP, s, t, hP, hs, hst, hp⟩ := pat
  obtain ⟨Y, iY, hY, e, hi, hr⟩ := Boxes.from_boxes hP
    (Finset.coe_nonempty.mpr hs) (Finset.disjoint_coe.mpr hst)
    (Boxes.same_of_pattern hst (hp X))
  refine ⟨Y, iY, hY, Boxes.lamp.comp e, ?_, hr⟩
  intro x z h
  exact hi (congrArg RegularWreathProduct.left h)

/-- A nontrivial residual element of one member of B gives two auxiliary
sites with equal image. The resulting homomorphism takes values in lamps. -/
theorem aux_embed_res {B D : QVar.{u}} {Z X : Type u} [Group Z] [Group X] [Group.FG X]
    (hZ : B Z) (t : Z) (ht : t ≠ 1) (hr : t ∈ res D Z) :
    ∃ (P : Type u) (_ : Group P), B P ∧ ∃ e : X →* (P → X),
      Function.Injective e ∧ ∀ x, (⟨e x, 1⟩ : X ≀ᵣ P) ∈ res D (X ≀ᵣ P) := by
  exact Boxes.from_boxes hZ (Set.singleton_nonempty 1)
    (by simp [Ne.symm ht]) (Boxes.same_of_res t hr)

end K855

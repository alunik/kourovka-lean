import ProdMin.StrongBase
import ProdMin.StrongWalk
import ProdMin.StrongDecode
import ProdMin.StrongAssemble
import ProdMin.StrongDiag
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Uniform rectangles at ω₂

The descending walks at ω₂ use the initial order of ω₁ for the index of each step.
The stationary partition supplies the pair of tags needed by the list decoder.
-/

namespace ProdMin.Strong
open Cardinal Order Set

private theorem smallOrder :
    ∃ K : Type, ∃ (_ : LinearOrder K), ∃ (_ : WellFoundedLT K),
      ∃ (_ : IsRegularCardinalOrder K), Nonempty K ∧ NoMaxOrder K ∧ Infinite K ∧
        #K = ℵ₁ ∧ #K = succ #ℕ := by
  let κ := (ℵ₁ : Cardinal.{0})
  let K := κ.ord.ToType
  have hκ : κ.IsRegular := Cardinal.isRegular_aleph_one
  have hK : #K = κ := Cardinal.mk_ord_toType κ
  have : Infinite K := Cardinal.aleph0_le_mk_iff.mp (hK.symm ▸ hκ.aleph0_le)
  have : IsRegularCardinalOrder K := ⟨by
    unfold K
    rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    Cardinal.noMaxOrder hκ.aleph0_le, inferInstance, hK, ?_⟩
  rw [hK, mk_nat, succ_aleph0]

private theorem tags {A K : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    [Nonempty A] [NoMaxOrder A] [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
    [Nonempty K] [NoMaxOrder K] [Infinite K] (h : #A = succ #K) :
    ∃ tag : A → K × A, ∀ p, Rich K {x | tag x = p} := by
  apply partition h
  have hk : #K ≤ #A := by rw [h]; exact le_succ _
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact (mul_le_mul' hk le_rfl).trans (mul_eq_self ((aleph0_le_mk K).trans hk)).le


/-- A uniform rectangle in every cofinal family of strictly increasing finite tuples.
The lower tuple also avoids the prescribed finite masks of the upper tuple. -/
theorem prOne {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    [Nonempty A] [NoMaxOrder A] (h : #A = succ ℵ₁) :
    ∃ c : A → A → A, ∀ (m : ℕ) (S : Set (Fin m → A)),
      (∀ x : A, ∃ f ∈ S, StrictMono f ∧ ∀ i, x < f i) →
      ∀ (D : A → Finset A) (γ : A), ∃ f ∈ S, ∃ g ∈ S, StrictMono f ∧ StrictMono g ∧
        (∀ i j, f i < g j) ∧ ∀ i j, f i ∉ D (g j) ∧ c (f i) (g j) = γ := by
  obtain ⟨K, ord, wf, reg, ne, nm, inf, hk, hK⟩ := smallOrder
  have hA : #A = succ #K := by rw [hk, h]
  obtain ⟨tag, ht⟩ := tags hA
  obtain ⟨W, head, walk⟩ := walks hA
  obtain ⟨bits, d, hd⟩ := diagonal hK
  obtain ⟨c, hc⟩ := decode (A := A) bits d hd
  refine ⟨fun a b => c ((W a b).map tag), ?_⟩
  intro m S hS D γ
  choose x hx hm hgt using hS
  obtain ⟨a, b, U, V, P, hu, hv, split⟩ :=
    assemble hA W head walk tag γ (fun i => ht (i,γ)) x hgt D
  obtain ⟨i, j, hij, hij'⟩ := hc m γ U V P hu hv
  refine ⟨x (a j), hx _, x (b i), hx _, hm _, hm _, fun u v => (split i j hij u v).1, ?_⟩
  intro u v
  obtain ⟨_, hmask, he⟩ := split i j hij u v
  exact ⟨hmask, (congrArg c he).trans (hij' u v)⟩

end ProdMin.Strong

#print axioms ProdMin.Strong.prOne

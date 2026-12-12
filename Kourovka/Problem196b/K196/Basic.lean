import K196.Pushout
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.IndexNormal

namespace K196
open Subgroup

variable {G : Type*} [Group G]

def edge (A : Bool → Subgroup G) : Subgroup G := A true ⊓ A false

def HasLaw (D : Subgroup G) : Prop :=
  ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ f : ℕ → G, (∀ i, f i ∈ D) → FreeGroup.lift f w = 1

def leafGroup (A : Bool → Subgroup G) (i : Bool) (K R : Subgroup G) (r : G) : Subgroup G :=
  Subgroup.closure ({x | x ∈ A (!i) ∧ x ∈ K} ∪
    {x | ∃ t ∈ A (!i), r⁻¹ * t ∉ R ∧ ∃ a ∈ A i, a ∈ K ∧ x = t * a * t⁻¹})

def lower (G : Type*) [Group G] : Subgroup G where
  carrier := {x | ∀ S : Subgroup G, (S ⊔ Subgroup.zpowers x).FiniteIndex → S.FiniteIndex}
  one_mem' := by
    intro S h
    exact finiteIndex_of_le (sup_le le_rfl (zpowers_le.mpr S.one_mem) : S ⊔ zpowers 1 ≤ S)
  mul_mem' := by
    intro x y hx hy S h
    apply hx S
    apply hy (S ⊔ zpowers x)
    apply finiteIndex_of_le (H := S ⊔ zpowers (x * y))
    exact sup_le (le_sup_left.trans le_sup_left)
      (zpowers_le.mpr (Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_sup_right (mem_zpowers x)))
        (Subgroup.mem_sup_right (mem_zpowers y))))
  inv_mem' := by
    intro x hx S h
    rw [zpowers_inv] at h
    exact hx S h

theorem mem_lower {x : G} :
    x ∈ lower G ↔ ∀ S : Subgroup G, (S ⊔ Subgroup.zpowers x).FiniteIndex → S.FiniteIndex := Iff.rfl

theorem lower_map_mem {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    {x : G} (hx : x ∈ lower G) : f x ∈ lower Q := by
  intro S h
  have le : (S ⊔ zpowers (f x)).comap f ≤ S.comap f ⊔ zpowers x := by
    intro y hy
    have hm : f y ∈ (S.comap f ⊔ zpowers x).map f := by
      rw [Subgroup.map_sup, map_comap_eq_self_of_surjective hf, MonoidHom.map_zpowers]
      exact hy
    obtain ⟨z, hz, he⟩ := hm
    have hzy : y * z⁻¹ ∈ S.comap f := by
      rw [mem_comap, map_mul, map_inv, he, mul_inv_cancel]
      exact S.one_mem
    simpa using (S.comap f ⊔ zpowers x).mul_mem (Subgroup.mem_sup_left hzy) hz
  have hi : (S.comap f).FiniteIndex := mem_lower.mp hx _ (finiteIndex_of_le le)
  rwa [finiteIndex_iff, index_comap_of_surjective _ hf, ← finiteIndex_iff] at hi

instance lower_normal : (lower G).Normal where
  conj_mem _x hx g := lower_map_mem (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective hx

end K196

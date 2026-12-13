import K1829.ProjectSeed
import K1829.ProjectSwitch

set_option autoImplicit false

namespace K1829
open SemidirectProduct
namespace Projection
variable {F : GClass} {Q W U : Type} [Group Q] [Group W] [Group U]
  {φ : U →* MulAut Q} {ψ : U →* MulAut W}

/-- The inverse image of the normalizer of the complement on the added coordinate. -/
def shield (φ : U →* MulAut Q) (ψ : U →* MulAut W) : Subgroup (Double φ ψ) :=
  (complementNorm φ).comap (push φ (rightHom : W ⋊[ψ] U →* U))

theorem mem_shield (z : Double φ ψ) :
    z ∈ shield φ ψ ↔ ∀ u, φ u z.left = z.left :=
  normalizer_inr_iff (push φ (rightHom : W ⋊[ψ] U →* U) z)

theorem shield_mem (r : Rules F) (hc : F (fixed φ)) (hD : F (W ⋊[ψ] U)) :
    F (shield φ ψ) := by
  apply viaSubgroup r (Projection.insert φ ψ) (insert_injective φ ψ) (r.prod hc hD)
  intro z
  exact (mem_shield z).trans (insert_range _ _ _)

theorem swapped_mem (r : Rules F) (a : Coordinate φ ψ)
    (S : Subgroup (Double φ ψ)) (hS : F S) : F (S.comap a.swap) := by
  let g := a.swap.comp S.subtype
  have hgi : Function.Injective g := a.swap_bijective.injective.comp S.subtype_injective
  apply viaSubgroup r g hgi hS
  intro z
  constructor
  · intro hz
    exact ⟨⟨a.swap z,hz⟩, a.swap_swap z⟩
  · rintro ⟨y,rfl⟩
    change a.swap (a.swap y.val) ∈ S
    rw [a.swap_swap]
    exact y.property

theorem covers_swap (a : Coordinate φ ψ) :
    Covers ((shield φ ψ).comap a.swap) (shield φ ψ) := by
  intro z
  refine ⟨inl z.left, ?_, inr z.right, ?_, inl_left_mul_inr_right z⟩
  · rw [Subgroup.mem_comap, mem_shield]
    intro u
    change φ u (a.e 1) = a.e 1
    rw [map_one, map_one]
  · rw [mem_shield]
    exact fun u => map_one (φ u)

theorem double_mem [Finite Q] (r : Rules F) (a : Coordinate φ ψ)
    (hQ : F Q) (hc : F (fixed φ)) (hD : F (W ⋊[ψ] U))
    (hn : Abnormal (complementNorm φ)) : F (Double φ ψ) := by
  let : Finite (W ⋊[ψ] U) := r.finite hD
  let : Finite (Double φ ψ) := finiteSD _
  have hab : Abnormal (shield φ ψ) :=
    hn.comap _ (push_surjective _ _ rightHom_surjective)
  have hm : F (shield φ ψ) := shield_mem r hc hD
  exact r.abnormal _ _ (solvableSD _ (r.solv hQ) (r.solv hD))
    (hab.comap a.swap a.swap_bijective.surjective) hab
    (swapped_mem r a _ hm) hm (covers_swap a)

end Projection
open Projection

/-- Recover a single action from a semidirect product having the given direct coordinate. -/
theorem Rules.projectAction {F : GClass} (r : Rules F) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hall : AllP F q)
    {Q W U : Type} [Group Q] [Group W] [Group U] [Finite Q] [Finite W] [Finite U]
    (hQ : IsPGroup q Q) (hU : IsPGroup p U) (hcyc : IsCyclic U)
    (φ : U →* MulAut Q) (ψ : U →* MulAut W) (e : W →* Q) (s : Q →* W)
    (hs : ∀ x, e (s x) = x) (heq : ∀ u w, e (ψ u w) = φ u (e w))
    (hseq : ∀ u x, s (φ u x) = ψ u (s x))
    (hc : ∀ w, e w = 1 → ∀ x, Commute w (s x))
    (hD : F (W ⋊[ψ] U)) : F (Q ⋊[φ] U) := by
  let a : Coordinate φ ψ := ⟨e,s,hs,heq,hseq,hc⟩
  have hfix : F (fixed φ) := hall _ (hQ.to_subgroup _)
  have hn := abnormal_norm hp hq hne φ hQ hU
  have ht := double_mem r a (hall Q hQ) hfix hD hn
  exact cancel r φ rightHom rightHom_surjective (fun u v => mul_comm' u v) hD ht

end K1829

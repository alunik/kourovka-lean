import K855.EnlargeFin
import K855.EnlargeInf
import K855.Boxes

/-! Extension embedding into the residual when the quotient embeds in a residual. -/
noncomputable section
namespace K855
open Enlarge
universe u

theorem enlarge {B D : QVar.{u}} {K U : Type u} [Group K] [Group U] [Group.FG K]
    (f : K →* U) (hs : Function.Surjective f) (hu : SClass B D U)
    (hne : ∃ (Z : Type u) (_ : Group Z), B Z ∧ ∃ t : Z, t ∈ res D Z ∧ t ≠ 1) :
    ∃ (Y : Type u) (_ : Group Y), B Y ∧ ∃ e : K →* (f.ker ≀ᵣ Y),
      Function.Injective e ∧ ∀ k, e k ∈ res D (f.ker ≀ᵣ Y) := by
  obtain ⟨Y, iY, i, hY, hi, hr⟩ := hu
  obtain ⟨j, hj⟩ := extension f hs
  cases finite_or_infinite U with
  | inl hU =>
    obtain ⟨Z, iZ, hZ, t, ht, hne⟩ := hne
    let _ : Group.FG f.ker := Subgroup.fg_of_index_ne_zero f.ker
    obtain ⟨P, iP, hP, e, he, he'⟩ := aux_embed_res (X := f.ker) hZ t hne ht
    refine ⟨Y × P, inferInstance, B.pair hY hP, (liftW i hi e).comp j,
      (liftW_injective i hi e he).comp hj, ?_⟩
    intro k
    exact liftW_res i hi hr e (finite_lamps i e he') (j k)
  | inr hU =>
    let _ : Group.FG U := Group.fg_of_surjective hs
    obtain ⟨e, he, he'⟩ := infinite_lamps (X := f.ker) i hi hr
    refine ⟨Y × Y, inferInstance, B.pair hY hY, (liftW i hi e).comp j,
      (liftW_injective i hi e he).comp hj, ?_⟩
    intro k
    exact liftW_res i hi hr e he' (j k)

end K855

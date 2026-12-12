import Width.Support
import Width.Encode
import Mathlib.Algebra.Group.Units.Equiv

/-! Strong boundedness of every Cartesian power of the full symmetric group
on the countably infinite set F. -/
noncomputable section
namespace Width

/-- Realize U as the identity fiber and transport left shifts of the first coordinate. -/
private theorem support_shifts (U : Set F) (hu : U.Infinite) (hu' : Uᶜ.Infinite) :
    ∃ (c : F → F) (s : ℕ → H), (∀ x ∈ U, c x = 1) ∧
      ∀ n x, c (s n x) = FreeGroup.of n * c x := by
  classical
  let V : Set (F × ℕ) := {x | x.1 = 1}
  have hv : V.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((1 : F), n))
      (fun _ _ h => congrArg Prod.snd h) (fun _ => rfl)
  obtain ⟨w, hw⟩ := exists_ne (1 : F)
  have hv' : Vᶜ.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (w, n))
      (fun _ _ h => congrArg Prod.snd h) (fun _ => hw)
  let _ : Infinite U := hu.to_subtype
  let _ : Infinite ↥(Uᶜ) := hu'.to_subtype
  let _ : Infinite V := hv.to_subtype
  let _ : Infinite ↥(Vᶜ) := hv'.to_subtype
  let f : U ≃ V := Classical.choice inferInstance
  let g : ↥(Uᶜ) ≃ ↥(Vᶜ) := Classical.choice inferInstance
  let e := (Equiv.Set.compl f).symm g
  let s (n : ℕ) : H :=
    (e.val.trans (Equiv.prodCongr (Equiv.mulLeft (FreeGroup.of n)) (Equiv.refl ℕ))).trans e.val.symm
  refine ⟨fun x => (e.val x).1, s, ?_, ?_⟩
  · intro x hx
    have he : e.val x = (f ⟨x, hx⟩).val := e.property ⟨x, hx⟩
    change (e.val x).1 = 1
    rw [he]
    exact (f ⟨x, hx⟩).property
  · intro n x
    simp only [s, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

private theorem support_colour {U : Set F} {c : F → F} (hc : ∀ x ∈ U, c x = 1)
    (p : H) (hp : SupportedOn U p) (x : F) : c (p x) = c x := by
  by_cases hx : x ∈ U
  · have hy : p x ∈ U := by
      by_contra hy
      have h : p x = x := p.injective (hp (p x) hy)
      exact hy (h.symm ▸ hx)
    rw [hc _ hy, hc _ hx]
  · rw [hp x hx]

/-- For the chosen support, one tuple conjugates the whole countable sequence
of shifts to their perturbations. The length can be arbitrary across coordinates. -/
private theorem bound_support {I : Type} (l : (I → H) → ℕ) (hl : IsLen l)
    (U : Set F) (hu : U.Infinite) (hu' : Uᶜ.Infinite) :
    ∃ L, ∀ a : I → H, (∀ i, SupportedOn U (a i)) → l a ≤ L := by
  obtain ⟨c, s, hc, hs⟩ := support_shifts U hu hu'
  let S (n : ℕ) : I → H := fun _ => s n
  by_contra h
  have hk (n : ℕ) : ∃ a : I → H, (∀ i, SupportedOn U (a i)) ∧
      2 * l (S n) + n < l a := by
    by_contra hn
    exact h ⟨2 * l (S n) + n, fun a ha => le_of_not_gt fun hgt => hn ⟨a, ha, hgt⟩⟩
  choose k hsup hlarge using hk
  have ht (i : I) (n : ℕ) (x : F) :
      c ((k n i * s n) x) = FreeGroup.of n * c x := by
    rw [Equiv.Perm.mul_apply, support_colour hc _ (hsup n i), hs]
  choose u huconj using fun i => code_perm c s (fun n => k n i * s n) hs (ht i)
  have he (n : ℕ) : k n = u * S n * u⁻¹ * (S n)⁻¹ := by
    funext i
    change k n i = u i * s n * (u i)⁻¹ * (s n)⁻¹
    rw [huconj i n, mul_inv_cancel_right]
  have hb (n : ℕ) : l (k n) ≤ 2 * l (S n) + 2 * l u := by
    rw [he]
    have h1 := hl.mul (u * S n * u⁻¹) (S n)⁻¹
    have h2 := hl.mul (u * S n) u⁻¹
    have h3 := hl.mul u (S n)
    rw [hl.inv] at h1 h2
    omega
  exact (not_lt_of_ge (hb (2 * l u))) (hlarge _)

theorem sym_strong (I : Type) : Strong (I → H) := by
  intro l hl
  exact bound_of_support l hl (bound_support l hl)

end Width

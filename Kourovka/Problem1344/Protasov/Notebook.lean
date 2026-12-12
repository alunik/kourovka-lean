import Protasov.Tree
import Protasov.Finite
import Protasov.Refine

/-! Passing to one coloring and translating the constraints to the original right product. -/
namespace Protasov
open scoped Pointwise

private theorem global_sat (t : Request → ℕ)
    (h : ∀ S : Finset Star, ∃ c : G → Color, ∀ s ∈ S, Holds t s c) :
    ∃ c : G → Color, ∀ s, Holds t s c := by
  let C : Star → Set (G → Color) := fun s => {c | Holds t s c}
  have closed (s : Star) : IsClosed (C s) := by
    have hne (y : G) : IsClosed {c : G → Color | c y ≠ s.2.1} := by
      have heval : Continuous (fun c : G → Color => c y) := continuous_apply y
      exact ((isOpen_discrete ({s.2.1} : Set Color)).preimage heval).isClosed_compl
    have eq : C s = {c : G → Color | c (center t s) ≠ s.2.1} ∪
        ⋂ j, {c : G → Color | c (leaf s j) ≠ s.2.1} := by
      ext c
      simp only [C, Holds, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter]
      exact imp_iff_not_or
    rw [eq]
    exact (hne _).union (isClosed_iInter fun j => hne _)
  have finite (S : Finset Star) : (⋂ s ∈ S, C s).Nonempty := by
    obtain ⟨c, hc⟩ := h S
    exact ⟨c, Set.mem_iInter₂.mpr hc⟩
  obtain ⟨c,hc⟩ := CompactSpace.iInter_nonempty closed finite
  exact ⟨c, Set.mem_iInter.mp hc⟩

private theorem no_cover (t : Request → ℕ) (c : G → Color)
    (h : ∀ s, Holds t s c) (i : Color) (F : Finset G) (hF : F.card ≤ 4) :
    ({x : G | c x = i} : Set G)⁻¹ * {x : G | c x = i} * (F : Set G) ≠ Set.univ := by
  classical
  intro heq
  let e : ↥F → Fin 4 := fun z => Fin.castLE hF (F.equivFin z)
  have inj : Function.Injective e := by
    intro z w he
    exact F.equivFin.injective (Fin.ext (congrArg (fun j : Fin 4 => j.val) he))
  let f : Fin 4 → G := fun j =>
    if hj : ∃ z, e z = j then hj.choose.val⁻¹ else 1
  have hf (z : ↥F) : f (e z) = z.val⁻¹ := by
    have hz : ∃ w, e w = e z := ⟨z, rfl⟩
    simp only [f, dite_eq_left hz, inj hz.choose_spec]
  let y : G := FreeGroup.of (t (i,f))
  have hy : y⁻¹ ∈ ({x : G | c x = i} : Set G)⁻¹ * {x : G | c x = i} * (F : Set G) := by
    rw [heq]
    exact Set.mem_univ _
  obtain ⟨u,hu,z,hz,huz⟩ := Set.mem_mul.mp hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hu
  have hz' : z ∈ F := hz
  change c a⁻¹ = i at ha
  change c b = i at hb
  have hcenter : (b * z) * y = a⁻¹ := by
    calc
      _ = a⁻¹ * ((a * b * z) * y) := by group
      _ = _ := by rw [huz]; simp
  have bad := h (b * z, (i,f))
  change c ((b * z) * y) = i → ∀ j, c ((b * z) * f j) ≠ i at bad
  apply bad (hcenter ▸ ha) (e ⟨z,hz'⟩)
  simpa only [hf, mul_inv_cancel_right] using hb

/-- A four-cell counterexample to I. V. Protasov's Problem 13.44. -/
theorem kourovka_13_44 :
    ∃ c : FreeGroup ℕ → Fin 4, Function.Surjective c ∧
      ∀ i : Fin 4, ∀ F : Finset (FreeGroup ℕ), F.card ≤ 4 →
        ({x : FreeGroup ℕ | c x = i} : Set (FreeGroup ℕ))⁻¹ *
          {x : FreeGroup ℕ | c x = i} * (F : Set (FreeGroup ℕ)) ≠ Set.univ := by
  obtain ⟨t, ht⟩ := exists_separable
  obtain ⟨c, hc⟩ := global_sat t (finite_sat t ht)
  obtain ⟨d, hd, href⟩ := refine_colors c
  refine ⟨d, hd, ?_⟩
  intro i F hF
  obtain ⟨x, hx⟩ := hd i
  have hsub : {y : G | d y = i} ⊆ {y : G | c y = c x} :=
    fun y hy => href y x (Eq.trans hy hx.symm)
  refine fun eq => no_cover t c hc (c x) F hF (Set.eq_univ_of_forall ?_)
  intro z
  have hz : z ∈ ({y : G | d y = i} : Set G)⁻¹ * {y : G | d y = i} * (F : Set G) :=
    eq.symm ▸ Set.mem_univ z
  exact Set.mul_subset_mul (Set.mul_subset_mul (Set.inv_subset_inv.mpr hsub) hsub)
    (Set.Subset.refl _) hz

end Protasov

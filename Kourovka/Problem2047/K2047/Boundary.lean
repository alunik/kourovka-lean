import K2047.Weak

open Set MeasureTheory
namespace K2047

theorem minimal (ρ : Act) (h : concentrates ρ) (x : X) :
    Dense (range fun g : G => ρ g x) := by
  refine dense_iff_inter_open.mpr ?_
  intro U ho hn
  obtain ⟨g,hg⟩ := h ⟨Measure.dirac x, inferInstance⟩ U ho hn 1 one_pos
  refine ⟨ρ g x, ?_, g, rfl⟩
  by_contra hx
  change 1 - (1 : ℝ) < (Measure.dirac x).real (ρ g ⁻¹' U) at hg
  rw [measureReal_def, Measure.dirac_apply' x (ho.preimage (ρ g).continuous).measurableSet,
    Set.indicator_of_notMem (show x ∉ ρ g ⁻¹' U from hx)] at hg
  simp at hg

theorem fixed_open (f : Gen) (ht : transfers f) :
    ¬ Dense {x : X | ∀ g : G, FreeGroup.lift f g x = x → g = 1} := by
  have hC : IsOpen (C true) :=
    isOpenMap_inr _ ((isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply 0 : Continuous fun x : Bits => x 0))
  have ne : (C true).Nonempty := ⟨.inr (fun _ => true), _, rfl, rfl⟩
  intro hd
  obtain ⟨x, hx, hfree⟩ := hd.inter_open_nonempty _ hC ne
  exact FreeGroup.of_ne_one (α := A) (.inr 0) (hfree _ (by
    rw [FreeGroup.lift_apply_of]
    exact ht.2.2 0 x hx))

end K2047

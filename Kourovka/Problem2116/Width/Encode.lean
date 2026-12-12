import Width.Basic

/-! Two actions which project onto the left regular action of the free group
are simultaneously conjugate by transport from the fiber over the identity.
Outside the specified invariant subset both actions have to be trivial. -/
noncomputable section
namespace Width

variable {Y : Type}

private theorem lift_rule (P : Y → Prop) (c : Y → F) (s : ℕ → Equiv.Perm Y)
    (hs : ∀ i x, P x → P (s i x) ∧ c (s i x) = FreeGroup.of i * c x)
    (hs0 : ∀ i x, ¬ P x → s i x = x) (w : F) :
    (∀ x, P x → P (FreeGroup.lift s w x) ∧ c (FreeGroup.lift s w x) = w * c x) ∧
    (∀ x, ¬ P x → FreeGroup.lift s w x = x) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simpa only [FreeGroup.lift_apply_of] using And.intro (hs i) (hs0 i)
  | inv_of i ih =>
    rw [map_inv]
    constructor
    · intro x hx
      let y := (FreeGroup.lift s (FreeGroup.of i))⁻¹ x
      have hy : FreeGroup.lift s (FreeGroup.of i) y = x :=
        Equiv.apply_symm_apply _ _
      have py : P y := by
        by_contra hn
        exact hn ((hy.symm.trans (ih.2 y hn)) ▸ hx)
      refine ⟨py, ?_⟩
      have hh := (ih.1 y py).2
      rw [hy] at hh
      exact (inv_mul_cancel_left _ _).symm.trans (congrArg (fun z => (FreeGroup.of i)⁻¹ * z) hh.symm)
    · intro x hx
      exact (Equiv.Perm.inv_eq_iff_eq).2 (ih.2 x hx).symm
  | mul u v hu hv =>
    rw [map_mul]
    constructor
    · intro x hx
      obtain ⟨p, e⟩ := hv.1 x hx
      obtain ⟨q, f⟩ := hu.1 _ p
      exact ⟨q, f.trans (by rw [e, mul_assoc])⟩
    · intro x hx
      rw [Equiv.Perm.mul_apply, hv.2 x hx, hu.2 x hx]

private def twist (c : Y → F) (s t : ℕ → Equiv.Perm Y) (x : Y) : Y :=
  (FreeGroup.lift t (c x) * (FreeGroup.lift s (c x))⁻¹) x

private theorem twist_color (P : Y → Prop) (c : Y → F) (s t : ℕ → Equiv.Perm Y)
    (hs : ∀ i x, P x → P (s i x) ∧ c (s i x) = FreeGroup.of i * c x)
    (ht : ∀ i x, P x → P (t i x) ∧ c (t i x) = FreeGroup.of i * c x)
    (hs0 : ∀ i x, ¬ P x → s i x = x) (ht0 : ∀ i x, ¬ P x → t i x = x)
    (x : Y) : c (twist c s t x) = c x := by
  unfold twist
  rw [Equiv.Perm.mul_apply, ← map_inv]
  by_cases hx : P x
  · obtain ⟨py, ey⟩ := (lift_rule P c s hs hs0 (c x)⁻¹).1 x hx
    rw [((lift_rule P c t ht ht0 (c x)).1 _ py).2, ey, mul_inv_cancel_left]
  · rw [(lift_rule P c s hs hs0 (c x)⁻¹).2 x hx, (lift_rule P c t ht ht0 (c x)).2 x hx]

private theorem twist_inv (P : Y → Prop) (c : Y → F) (s t : ℕ → Equiv.Perm Y)
    (hs : ∀ i x, P x → P (s i x) ∧ c (s i x) = FreeGroup.of i * c x)
    (ht : ∀ i x, P x → P (t i x) ∧ c (t i x) = FreeGroup.of i * c x)
    (hs0 : ∀ i x, ¬ P x → s i x = x) (ht0 : ∀ i x, ¬ P x → t i x = x)
    (x : Y) : twist c t s (twist c s t x) = x := by
  rw [twist, twist_color P c s t hs ht hs0 ht0]
  simp only [twist, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem code_full (P : Y → Prop) (c : Y → F) (s t : ℕ → Equiv.Perm Y)
    (hs : ∀ i x, P x → P (s i x) ∧ c (s i x) = FreeGroup.of i * c x)
    (ht : ∀ i x, P x → P (t i x) ∧ c (t i x) = FreeGroup.of i * c x)
    (hs0 : ∀ i x, ¬ P x → s i x = x) (ht0 : ∀ i x, ¬ P x → t i x = x) :
    ∃ u : Equiv.Perm Y, (∀ i, u * s i * u⁻¹ = t i) ∧
      (∀ x, u x = (FreeGroup.lift t (c x) * (FreeGroup.lift s (c x))⁻¹) x) ∧
      (∀ x, u⁻¹ x = (FreeGroup.lift s (c x) * (FreeGroup.lift t (c x))⁻¹) x) := by
  let u : Equiv.Perm Y :=
    ⟨twist c s t, twist c t s, twist_inv P c s t hs ht hs0 ht0,
      twist_inv P c t s ht hs ht0 hs0⟩
  refine ⟨u, ?_, fun _ => rfl, fun _ => rfl⟩
  intro i
  apply (mul_inv_eq_iff_eq_mul).2
  apply Equiv.ext
  intro x
  change twist c s t (s i x) = t i (twist c s t x)
  by_cases hx : P x
  · unfold twist
    rw [(hs i x hx).2, map_mul, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      mul_inv_rev]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  · rw [hs0 i x hx]
    have he : twist c s t x = x := by
      rw [twist, Equiv.Perm.mul_apply, ← map_inv, (lift_rule P c s hs hs0 (c x)⁻¹).2 x hx,
        (lift_rule P c t ht ht0 (c x)).2 x hx]
    rw [he, ht0 i x hx]

theorem code_perm (c : Y → F) (s t : ℕ → Equiv.Perm Y)
    (hs : ∀ i x, c (s i x) = FreeGroup.of i * c x)
    (ht : ∀ i x, c (t i x) = FreeGroup.of i * c x) :
    ∃ u : Equiv.Perm Y, ∀ i, u * s i * u⁻¹ = t i := by
  obtain ⟨u, hu, _⟩ := code_full (fun _ => True) c s t
    (fun i x _ => ⟨trivial, hs i x⟩) (fun i x _ => ⟨trivial, ht i x⟩)
    (fun _ _ h => (h trivial).elim) (fun _ _ h => (h trivial).elim)
  exact ⟨u, hu⟩

end Width

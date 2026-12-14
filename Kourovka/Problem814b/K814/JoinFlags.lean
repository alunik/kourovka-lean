import K814.Action
import K814.Layer

namespace K814

variable {G W : Type} [Group G] [Group W]

/-- A rank-one series cannot be refined by another isolated series.
If two elements formerly tied were separated, cancelling suitable
nonzero powers would contradict the strict separation of lower levels. -/
theorem ISeries.iff_of_imp {r s : G → G → Prop} (hr : ISeries r) (hs : ISeries s)
    (imp : ∀ x y, r x y → s x y) (x y : G) : r x y ↔ s x y := by
  refine ⟨imp _ _, ?_⟩
  intro hxy
  by_contra hn
  have hx : x ≠ 1 := fun e => hn (e.symm ▸ hr.bot y)
  have hyx := imp y x ((hr.total x y).resolve_left hn)
  obtain ⟨m,n,hm,hn',hsmall⟩ := hs.rankOne x y hx hxy hyx
  have hpow := (hr.zpowLevel x m hm).2
  have hinv := hr.trans (hr.inv _) (hr.zpowLevel y n hn').1
  have eq : x^m = (x^m*y^n)*(y^n)⁻¹ := (mul_inv_cancel_right _ _).symm
  rw [eq] at hpow
  rcases hr.total (x^m*y^n) y with h | h
  · exact hn (hr.trans hpow (hr.mul h hinv))
  · exact hsmall (imp _ _ (hr.trans hpow (hr.mul (hr.refl _) (hr.trans hinv h))))

theorem Ranked.injective {w : G → ℕ} {n : ℕ} {ρ : G →* Equiv.Perm Vec}
    (hr : Ranked w n ρ) : Function.Injective ρ := by
  intro x y e
  by_contra hne
  have d : x*y⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  apply hr.2.2 _ d
  intro z
  rw [map_mul, map_inv, e, mul_inv_cancel]
  rfl

/-- Strictly different indices are separated by the coordinate kernels.
The no-refinement property then deals with coincident indices. -/
theorem ranked_induced {s : G → G → Prop} {r : W → W → Prop}
    {n : ℕ} {w : G → ℕ} (hs : ISeries s) (idx : Indexing s n w)
    (f : G →* W) (ρ : W →* Equiv.Perm Vec) (hrk : Ranked w n (ρ.comp f))
    (hr : ISeries r) (layers : ∀ (x y : W) (i : ℕ),
      (∀ j, i ≤ j → ∀ z, ρ x z j = z j) → (¬ ∀ z, ρ y z i = z i) → ¬ r y x) :
    Function.Injective f ∧ ∀ x y, r (f x) (f y) ↔ s x y := by
  have inj : Function.Injective f := fun _ _ e => hrk.injective (congrArg ρ e)
  refine ⟨inj, (hr.pull f inj).iff_of_imp hs ?_⟩
  intro x y h
  apply (idx.level x y).mpr
  by_contra! hlt
  have hx : x ≠ 1 := by
    intro e
    rw [(idx.zero x).mpr e] at hlt
    exact Nat.not_lt_zero _ hlt
  exact layers (f y) (f x) (w x)
    (fun j hj => hrk.2.1 y j (hlt.trans_le hj)) (hrk.2.2 x hx) h

end K814

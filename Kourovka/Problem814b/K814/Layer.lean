import K814.ExistSeries
import K814.Polynomial

/-!
# A series adapted to a triangular action

The subgroup fixing all coordinates from an index onward is normal and
isolated. At each index, first compare in the quotient by this subgroup
and keep the preceding series inside the kernel.
-/

namespace K814

variable {W : Type} [Group W]

private theorem pol_eq_of_vars {X J : Type} {v : J → X → ℚ} {p : X → ℚ}
    (hp : Pol v p) (z w : X) (eq : ∀ j, v j z = v j w) : p z = p w := by
  induction hp with
  | const c => rfl
  | var j => exact eq j
  | add _ _ hf hg => exact congrArg₂ (· + ·) hf hg
  | mul _ _ hf hg => exact congrArg₂ (· * ·) hf hg

private theorem shift_eq {f : Vec → Vec} {n : ℕ} (hf : Tri f n) (i : ℕ)
    (z w : Vec) (eq : ∀ j, i < j → z j = w j) : f z i - z i = f w i - w i :=
  pol_eq_of_vars (hf.1 i) z w (fun j => eq j.val j.property)

private def layerKernel (ρ : W →* Equiv.Perm Vec) (i : ℕ) : Subgroup W where
  carrier := {x | ∀ j, i ≤ j → ∀ z, ρ x z j = z j}
  one_mem' := by
    intro j _ z
    rw [map_one]
    rfl
  mul_mem' := by
    intro x y hx hy j hj z
    rw [map_mul, Equiv.Perm.mul_apply, hx j hj, hy j hj]
  inv_mem' := by
    intro x hx j hj z
    rw [map_inv, Equiv.Perm.inv_def]
    simpa only [Equiv.apply_symm_apply] using (hx j hj ((ρ x).symm z)).symm

private theorem layer_normal (ρ : W →* Equiv.Perm Vec) {n : ℕ}
    (tri : ∀ x : W, Tri (ρ x) n) (i : ℕ) : (layerKernel ρ i).Normal := by
  constructor
  intro x hx a j hj z
  rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have e := shift_eq (tri a) j (ρ x ((ρ a).symm z)) ((ρ a).symm z)
    (fun k hk => hx k (hj.trans hk.le) _)
  rw [hx j hj, Equiv.apply_symm_apply] at e
  simpa only [sub_add_cancel] using congrArg (· + (ρ a).symm z j) e

/-- Once higher coordinates are fixed, the displacement is constant
along an orbit. Iterating the permutation multiplies it by the exponent. -/
private theorem shift_pow (ρ : W →* Equiv.Perm Vec) {n : ℕ} {x : W}
    (tri : Tri (ρ x) n) (i : ℕ) (fixed : ∀ k, i < k → ∀ z, ρ x z k = z k)
    (m : ℕ) (z : Vec) : ρ (x ^ m) z i - z i = (m : ℚ) * (ρ x z i - z i) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, Equiv.Perm.mul_apply]
    have step := shift_eq tri i (ρ x z) z (fun k hk => fixed k hk z)
    calc
      _ = (ρ (x ^ m) (ρ x z) i - ρ x z i) + (ρ x z i - z i) :=
        (sub_add_sub_cancel _ _ _).symm
      _ = _ := by rw [ih, step, Nat.cast_succ, add_mul, one_mul]

private theorem layer_isolated (ρ : W →* Equiv.Perm Vec) {n : ℕ}
    (tri : ∀ x : W, Tri (ρ x) n) (i : ℕ) (x : W) (m : ℕ)
    (hm : 0 < m) (hx : x ^ m ∈ layerKernel ρ i) : x ∈ layerKernel ρ i := by
  have fix (d j : ℕ) (hj : i ≤ j) (hd : n < j + d) : ∀ z, ρ x z j = z j := by
    induction d generalizing j with
    | zero => exact (tri x).2 j (by simpa using hd)
    | succ d ih =>
      have above (k : ℕ) (hk : j < k) := ih k (hj.trans hk.le) (by omega)
      intro z
      have e := shift_pow ρ (tri x) j above m z
      rw [hx j hj z, sub_self] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  intro j hj
  exact fix (n + 1) j hj (by omega)

/-- The triangular action may have a kernel. The initial series on W
orders this kernel as well. -/
theorem layer_of_tri (h : LN W) (ρ : W →* Equiv.Perm Vec) (n : ℕ)
    (tri : ∀ x : W, Tri (ρ x) n) :
    ∃ r : W → W → Prop, ISeries r ∧ ∀ (x y : W) (i : ℕ),
      (∀ j, i ≤ j → ∀ z, ρ x z j = z j) → (¬ ∀ z, ρ y z i = z i) → ¬ r y x := by
  have build (k : ℕ) : ∃ r : W → W → Prop, ISeries r ∧ ∀ (x y : W) (i : ℕ), i < k →
      x ∈ layerKernel ρ i → (¬ ∀ z, ρ y z i = z i) → ¬ r y x := by
    induction k with
    | zero =>
      obtain ⟨r, sr⟩ := series_of_ln h
      exact ⟨r, sr, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ k ih =>
      obtain ⟨r, sr, prior⟩ := ih
      let N := layerKernel ρ k
      have : N.Normal := layer_normal ρ tri k
      obtain ⟨s, ss⟩ := series_of_ln (isolated_quotient h N (layer_isolated ρ tri k))
      let f := QuotientGroup.mk' N
      have ker (x : W) : f x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
      refine ⟨_, lex_series ss sr f (MonoidHom.id W) (fun _ _ hx => hx), ?_⟩
      intro x y i hi hx hy hrel
      have hle := Nat.le_of_lt_succ hi
      have fx : f x = 1 := (ker _).mpr (fun j hj => hx j (hle.trans hj))
      simp only [lexRel, ite_eq_left fx, MonoidHom.id_apply] at hrel
      rcases hle.eq_or_lt with rfl | hlt
      · exact hy (((ker _).mp hrel.1) i le_rfl)
      · exact prior x y i hlt hx hy hrel.2
  obtain ⟨r, sr, cover⟩ := build (n + 1)
  refine ⟨r, sr, ?_⟩
  intro x y i hx hy
  have hi : i ≤ n := le_of_not_gt (fun hi => hy ((tri y).2 i hi))
  exact cover x y i (Nat.lt_succ_of_le hi) hx hy

/-- The series for a faithful triangular action. -/
theorem layer (h : LN W) (ρ : W →* Equiv.Perm Vec) (_inj : Function.Injective ρ)
    (n : ℕ) (tri : ∀ x : W, Tri (ρ x) n) :
    ∃ r : W → W → Prop, ISeries r ∧ ∀ (x y : W) (i : ℕ),
      (∀ j, i ≤ j → ∀ z, ρ x z j = z j) → (¬ ∀ z, ρ y z i = z i) → ¬ r y x :=
  layer_of_tri h ρ n tri

end K814

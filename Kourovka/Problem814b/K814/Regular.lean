import K814.Action
import K814.SumPoly

/-!
# The regular action in triangular coordinates

Left multiplication acts on integer vectors via the chart. Extend its
coordinate displacements to rational polynomials. Uniqueness on the
integer lattice gives the group law on all rational vectors.
-/

namespace K814

/-- Extend a polynomial in the higher integer coordinates to the same
polynomial in rational coordinates. -/
theorem extend_pol {i : ℕ} {f : IVec → ℚ}
    (h : Pol (fun j x => coords i j (up x)) f) :
    ∃ g : Vec → ℚ, Pol (coords i) g ∧ ∀ x, g (up x) = f x := by
  induction h with
  | const c => exact ⟨_, Pol.const c, fun _ => rfl⟩
  | var j => exact ⟨_, Pol.var j, fun _ => rfl⟩
  | add _ _ ih ik =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨k, hk, ek⟩ := ik
    exact ⟨_, hg.add hk, fun x => congrArg₂ (· + ·) (eg x) (ek x)⟩
  | mul _ _ ih ik =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨k, hk, ek⟩ := ik
    exact ⟨_, hg.mul hk, fun x => congrArg₂ (· * ·) (eg x) (ek x)⟩

/-- Forget the restriction on the indices of a polynomial. -/
theorem Pol.allCoords {i : ℕ} {f : Vec → ℚ} (h : Pol (coords i) f) :
    Pol (fun (j : ℕ) (z : Vec) => z j) f :=
  h.subst id (fun j => Pol.var j.val)

/-- Each coordinate of a triangular map is a polynomial in the coordinates. -/
theorem Tri.proj {f : Vec → Vec} {n : ℕ} (h : Tri f n) (i : ℕ) :
    Pol (fun (j : ℕ) (z : Vec) => z j) (fun z => f z i) := by
  simpa only [sub_add_cancel] using (h.1 i).allCoords.add (Pol.var i)

/-- A vector-valued polynomial map is determined by its integral values. -/
theorem vec_pol_ext {f g : Vec → Vec}
    (hf : ∀ i, Pol (fun (j : ℕ) (z : Vec) => z j) (fun z => f z i))
    (hg : ∀ i, Pol (fun (j : ℕ) (z : Vec) => z j) (fun z => g z i))
    (h : ∀ z : IVec, f (up z) = g (up z)) : f = g := by
  funext z i
  exact congrFun (pol_ext (hf i) (hg i) (fun x => congrFun (h x) i)) z

theorem Tri.agree {f g : Vec → Vec} {n m : ℕ} (hf : Tri f n) (hg : Tri g m)
    (h : ∀ z : IVec, f (up z) = g (up z)) : f = g :=
  vec_pol_ext hf.proj hg.proj h

variable {G : Type} [Group G] {w : G → ℕ} {n : ℕ} {r : G → G → Prop}

/-- Decoding the action ignores inactive coordinates. -/
theorem decode_regular (C : Chart w) (x : G) (z : IVec) :
    C.d (Regular C x z) = x * C.d z := by
  apply C.inj
  funext i
  by_cases hi : Active w i
  · rw [C.active _ hi]
    unfold Regular
    rw [C.active _ hi]
    abel
  · rw [C.inactive _ hi, C.inactive _ hi]

theorem regular_one (C : Chart w) (z : IVec) : Regular C 1 z = z := by
  funext i
  simp [Regular]

theorem regular_mul (C : Chart w) (x y : G) (z : IVec) :
    Regular C (x * y) z = Regular C x (Regular C y z) := by
  funext i
  change _ = Regular C y z i + C.c (x * C.d (Regular C y z)) i - C.c (C.d (Regular C y z)) i
  rw [decode_regular]
  unfold Regular
  rw [mul_assoc]
  abel

/-- The displacement only uses the higher coordinates of the argument. -/
private theorem regular_shift (C : Chart w) (x : G) (i : ℕ) :
    Pol (fun j z => coords i j (up z)) (fun z => (Regular C x z i : ℚ) - z i) := by
  let v := fun j z => coords i j (up z)
  have hd (j : ℕ) (hj : i < j) : Pol v (fun z => (C.c (C.d z) j : ℚ)) := by
    by_cases e : Active w j
    · simp only [C.active _ e]
      exact Pol.var (v := v) ⟨j, hj⟩
    · simp only [C.inactive _ e, Int.cast_zero]
      exact Pol.const 0
  have h := C.corr v (fun _ => x) C.d i (fun _ _ => Pol.const _) hd
  convert h.add (Pol.const (C.c x i)) using 1
  funext z
  simp only [Regular, Int.cast_sub, Int.cast_add]
  ring

private theorem regular_lift (C : Chart w) (x : G) (bound : w x ≤ n) :
    ∃ F : Vec → Vec, Tri F n ∧ (∀ z : IVec, F (up z) = up (Regular C x z)) ∧
      ∀ i, w x < i → ∀ z, F z i = z i := by
  choose p hp ep using fun i => extend_pol (regular_shift C x i)
  let F : Vec → Vec := fun z i => p i z + z i
  have fixed (i : ℕ) (hi : w x < i) (z : Vec) : F z i = z i := by
    have he : p i = fun _ => 0 := by
      apply pol_ext (hp i).allCoords (Pol.const 0)
      intro y
      change p i (up y) = 0
      rw [ep]
      simp [Regular, C.sum x (C.d y) i (Or.inl hi.le), C.above x i hi]
    change p i z + z i = z i
    rw [he, zero_add]
  refine ⟨F, ⟨?_, fun i hi => fixed i (bound.trans_lt hi)⟩, ?_, fixed⟩
  · intro i
    simp only [F, add_sub_cancel_right]
    exact hp i
  · intro z
    funext i
    change p i (up z) + (z i : ℚ) = _
    rw [ep, sub_add_cancel]
    rfl

/-- The regular action in chart coordinates has a ranked triangular
extension to rational vectors. -/
theorem regular_action (_s : ISeries r) (hw : Indexing r n w) (C : Chart w) :
    ∃ ρ : G →* Equiv.Perm Vec, Ranked w n ρ ∧
      ∀ x z, ρ x (up z) = up (Regular C x z) := by
  -- The chart and the numeric bound suffice once the series has been indexed.
  choose F tri integral above using fun x => regular_lift C x (hw.bounded x)
  have one : F 1 = id := by
    refine vec_pol_ext (tri 1).proj (fun i => Pol.var i) ?_
    intro z
    rw [integral, regular_one]
    rfl
  have prod (x y : G) : F (x * y) = F x ∘ F y := by
    refine vec_pol_ext (tri _).proj
      (fun i => ((tri x).proj i).subst (F y) (tri y).proj) ?_
    intro z
    rw [Function.comp_apply, integral, integral, integral, regular_mul]
  let e (x : G) : Equiv.Perm Vec := {
    toFun := F x
    invFun := F x⁻¹
    left_inv := by
      intro z
      change (F x⁻¹ ∘ F x) z = z
      rw [← prod, inv_mul_cancel, one]
      rfl
    right_inv := by
      intro z
      change (F x ∘ F x⁻¹) z = z
      rw [← prod, mul_inv_cancel, one]
      rfl }
  let ρ : G →* Equiv.Perm Vec := {
    toFun := e
    map_one' := Equiv.ext (fun z => congrFun one z)
    map_mul' := fun x y => Equiv.ext (fun z => congrFun (prod x y) z) }
  refine ⟨ρ, ⟨tri, above, ?_⟩, integral⟩
  intro x hx h
  have hlead := h (up (C.c 1))
  change F x (up (C.c 1)) (w x) = up (C.c 1) (w x) at hlead
  rw [integral] at hlead
  apply C.lead x hx
  simpa [up, Regular, C.dc, C.one] using hlead

end K814

import K516.OrbitCoset

/-! Detect double-coset membership by a single tuple in a free product. -/
noncomputable section
namespace K516.Orbit

variable {J ι : Type} [Group J]

/-- Collapse both generators of the abelian factor to one generator at the identity.
    Conjugation by an element of the first factor translates that generator. -/
private def diag (J : Type) [Group J] : Z2 →* ShiftGroup J J where
  toFun z := (SemidirectProduct.inl (FreeGroup.of (1 : J)) : ShiftGroup J J) ^
    (z.1.toAdd + z.2.toAdd)
  map_one' := by
    change _ ^ ((0 : ℤ) + 0) = 1
    simp
  map_mul' a b := by
    change _ ^ ((a.1.toAdd + b.1.toAdd) + (a.2.toAdd + b.2.toAdd)) =
      _ ^ (a.1.toAdd + a.2.toAdd) * _ ^ (b.1.toAdd + b.2.toAdd)
    rw [add_add_add_comm, zpow_add]

private theorem diag_t (J : Type) [Group J] :
    diag J t = SemidirectProduct.inl (FreeGroup.of (1 : J)) := by
  change (SemidirectProduct.inl (FreeGroup.of (1 : J)) : ShiftGroup J J) ^ ((1 : ℤ) + 0) = _
  simp

private theorem diag_s (J : Type) [Group J] :
    diag J s = SemidirectProduct.inl (FreeGroup.of (1 : J)) := by
  change (SemidirectProduct.inl (FreeGroup.of (1 : J)) : ShiftGroup J J) ^ ((0 : ℤ) + 1) = _
  simp

private def project (J : Type) [Group J] : CP J Z2 →* ShiftGroup J J :=
  CP.lift SemidirectProduct.inr (diag J)

private def index : Option (Option ι) → ι ⊕ Bool
  | none => .inr true
  | some none => .inr false
  | some (some i) => .inl i

private theorem index_injective : Function.Injective (index (ι := ι)) := by
  rintro (_ | _ | i) (_ | _ | j) <;> simp [index]

private def points (x : J) (b : Bool) := if b then x else 1

private theorem project_test (u : ι → J) (x : J) :
    (project J).comp (FreeGroup.lift (testTuple u x)) =
      (FreeGroup.lift (mixed u (points x))).comp (FreeGroup.map index) := by
  apply FreeGroup.ext_hom
  rintro (_ | _ | i)
  · simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.map.of, testTuple,
      index, mixed, project, map_mul, map_inv, CP.lift_left, CP.lift_right, diag_s]
    have h := SemidirectProduct.inl_aut (φ := shift J J) x (FreeGroup.of (1 : J))
    rw [shift_of, smul_eq_mul, mul_one, map_inv] at h
    exact h.symm
  · simp [testTuple, index, mixed, project, diag_t, points]
  · simp [testTuple, index, mixed, project]

/-- If x lies outside the subgroup, the orbits of 1 and x under it are disjoint. -/
private theorem two_orbits (u : ι → J) (x : J)
    (hu : Function.Injective (FreeGroup.lift u)) (hx : x ∉ (FreeGroup.lift u).range) :
    Function.Injective (fun z : FreeGroup ι × Bool => FreeGroup.lift u z.1 • points x z.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp [points, smul_eq_mul] at h ⊢
  · exact hu h
  · exfalso
    apply hx
    refine ⟨c⁻¹ * a, ?_⟩
    rw [map_mul, map_inv, h, inv_mul_cancel_left]
  · exfalso
    apply hx
    refine ⟨a⁻¹ * c, ?_⟩
    rw [map_mul, map_inv, ← h, inv_mul_cancel_left]
  · exact hu h

/-- Detect a commutation relation using two noncommuting permutations,
    killing all the old generators. -/
private def detect : Option (Option ι) → Equiv.Perm (Fin 3)
  | none => Equiv.swap 0 1
  | some none => Equiv.swap 1 2
  | some (some _) => 1

private theorem not_free_if_mem (u : ι → J) (x : J) (hx : x ∈ (FreeGroup.lift u).range) :
    ¬ Function.Injective (FreeGroup.lift (testTuple u x)) := by
  intro hf
  obtain ⟨w, hw⟩ := hx
  let l := FreeGroup.lift (testTuple u x)
  let old := FreeGroup.map (fun i : ι => some (some i))
  let a := FreeGroup.of (some none : Option (Option ι))
  let b := FreeGroup.of (none : Option (Option ι))
  let c := (old w)⁻¹ * b * old w
  have hOld : l.comp old = (CP.left J Z2).comp (FreeGroup.lift u) := by
    apply FreeGroup.ext_hom
    intro i
    simp [l, old, testTuple]
  have h1 : l (old w) = CP.left J Z2 x := by
    rw [← MonoidHom.comp_apply, hOld, MonoidHom.comp_apply, hw]
  have ha : l a = CP.right J Z2 t := by simp [l, a, testTuple]
  have hb : l b = CP.left J Z2 x * CP.right J Z2 s * (CP.left J Z2 x)⁻¹ := by
    simp [l, b, testTuple]
  have hc : l c = CP.right J Z2 s := by
    dsimp only [c]
    rw [map_mul, map_mul, map_inv, h1, hb]
    group
  have he : a * c = c * a := by
    apply hf
    change l _ = l _
    rw [map_mul l a c, map_mul l c a, ha, hc, ← map_mul, ← map_mul, mul_comm t s]
  let r := FreeGroup.lift (detect (ι := ι))
  have hr : r.comp old = 1 := by
    apply FreeGroup.ext_hom
    intro i
    simp [r, old, detect]
  have hrw : r (old w) = 1 := DFunLike.congr_fun hr w
  have hre := congrArg r he
  simp only [c, map_mul, map_inv, hrw, inv_one, one_mul, mul_one] at hre
  have hne : (Equiv.swap (1 : Fin 3) 2) * Equiv.swap 0 1 ≠
      Equiv.swap 0 1 * Equiv.swap 1 2 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    revert h0
    decide
  apply hne
  simpa [r, a, b, detect] using hre

/-- The two commuting generators become independent when their insertion
    points are in distinct left orbits. -/
theorem testTuple_free_iff (u : ι → J) (x : J) (hu : Function.Injective (FreeGroup.lift u)) :
    Function.Injective (FreeGroup.lift (testTuple u x)) ↔ x ∉ (FreeGroup.lift u).range := by
  constructor
  · exact fun hf hx => not_free_if_mem u x hx hf
  · intro hx
    have h := (mixed_free u (points x) hu (two_orbits u x hu hx)).1
    have hin : Function.Injective ((project J).comp (FreeGroup.lift (testTuple u x))) := by
      rw [project_test]
      exact h.comp (FreeGroup.map_injective index_injective)
    intro y z hyz
    exact hin (congrArg (project J) hyz)

/-- The enlarged tuple is free exactly outside the double coset U g V. -/
theorem tuple_free_iff (V : Subgroup J) (u : ι → J) (g x : J)
    (hu : Function.Injective (FreeGroup.lift u))
    (hstab : ∀ z ∈ (FreeGroup.lift u).range, ((z * g : J) : J ⧸ V) = (g : J ⧸ V) → z = 1) :
    Function.Injective (FreeGroup.lift (tuple V u g x)) ↔
      ¬ ∃ z ∈ (FreeGroup.lift u).range, ((z * g : J) : J ⧸ V) = (x : J ⧸ V) := by
  exact (testTuple_free_iff _ _ (adjoin_free V u g hu hstab)).trans
    (not_congr (adjoin_mem_iff V u g x hu hstab))

end K516.Orbit

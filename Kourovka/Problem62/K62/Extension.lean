import K62.Defs

/-! Normalized factor sets for central quotients, and their realization. -/
set_option autoImplicit false
namespace K62
universe u

/-- A table gives a group structure on the product of its two coordinate types. -/
theorem build {Q A : Type u} [Group Q] [CommGroup A] (f : Q → Q → A) (hf : Table f) :
    ∃ (G : Type u) (_ : Group G), Model G f := by
  let star (p q : A × Q) : A × Q := (p.1 * q.1 * f p.2 q.2, p.2 * q.2)
  let inverse (p : A × Q) : A × Q := ((p.1 * f p.2⁻¹ p.2)⁻¹, p.2⁻¹)
  have assoc (p q r : A × Q) : star (star p q) r = star p (star q r) := by
    apply Prod.ext
    · change p.1 * q.1 * f p.2 q.2 * r.1 * f (p.2 * q.2) r.2 =
          p.1 * (q.1 * r.1 * f q.2 r.2) * f p.2 (q.2 * r.2)
      calc
        _ = (p.1 * q.1 * r.1) * (f p.2 q.2 * f (p.2 * q.2) r.2) := by ac_rfl
        _ = _ := by rw [hf.2.2]; ac_rfl
    · exact mul_assoc p.2 q.2 r.2
  have unit (p : A × Q) : star (1,1) p = p := by
    simp only [star, one_mul, hf.1, mul_one]
  have cancel (p : A × Q) : star (inverse p) p = (1,1) := by
    simp only [star, inverse, mul_assoc, inv_mul_cancel]
  let law : Group (A × Q) :=
    @Group.ofLeftAxioms _ ⟨star⟩ ⟨inverse⟩ ⟨(1,1)⟩ assoc unit cancel
  exact ⟨A × Q, law, Equiv.refl _, fun _ _ => rfl⟩

/-- The kernel condition gives the central coordinate of each element relative to s. -/
private theorem fromSection {G Q : Type u} [Group G] [Group Q] (π : G →* Q)
    (hker : π.ker = Subgroup.center G) (s : Q → G)
    (hs : ∀ x, π (s x) = x) (hs1 : s 1 = 1) :
    ∃ (A : Type u) (_ : CommGroup A) (N : Q → Set Q) (f : Q → Q → A),
      Fits N f ∧ Model G f := by
  have central (a : Subgroup.center G) (g : G) : g * a = a * g :=
    Subgroup.mem_center_iff.mp a.property g
  let : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun a b => Subtype.ext (central b a) }
  have ker (g : G) : π g = 1 ↔ g ∈ Subgroup.center G := by
    rw [← hker, MonoidHom.mem_ker]
  let coord (g : G) : Subgroup.center G :=
    ⟨g * (s (π g))⁻¹, (ker _).mp (by rw [map_mul, map_inv, hs, mul_inv_cancel])⟩
  have decomp (g : G) : (coord g : G) * s (π g) = g :=
    inv_mul_cancel_right g (s (π g))
  let e : G ≃ (Subgroup.center G) × Q :=
    { toFun := fun g => (coord g, π g)
      invFun := fun p => p.1 * s p.2
      left_inv := decomp
      right_inv := by
        rintro ⟨a,x⟩
        have hx : π ((a : G) * s x) = x := by
          rw [map_mul, (ker a).mpr a.property, hs, one_mul]
        refine Prod.ext (Subtype.ext ?_) hx
        change (a : G) * s x * (s (π ((a : G) * s x)))⁻¹ = a
        rw [hx, mul_inv_cancel_right] }
  let f (x y : Q) := coord (s x * s y)
  have fac (x y : Q) : (f x y : G) * s (x * y) = s x * s y := by
    simpa only [map_mul, hs] using decomp (s x * s y)
  have table : Table f := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      apply mul_right_cancel (b := s (1 * x))
      rw [fac, hs1, one_mul, Subgroup.coe_one, one_mul, one_mul]
    · intro x
      apply Subtype.ext
      apply mul_right_cancel (b := s (x * 1))
      rw [fac, hs1, mul_one, Subgroup.coe_one, one_mul, mul_one]
    · intro x y z
      apply Subtype.ext
      apply mul_right_cancel (b := s (x * y * z))
      change ((f x y : G) * (f (x*y) z : G)) * s (x*y*z) =
        ((f y z : G) * (f x (y*z) : G)) * s (x*y*z)
      calc
        _ = s x * s y * s z := by rw [mul_assoc, fac, ← mul_assoc, fac]
        _ = s x * (s y * s z) := mul_assoc _ _ _
        _ = _ := by
          rw [mul_assoc x y z, mul_assoc (f y z : G), fac, ← mul_assoc (f y z : G),
              ← central (f y z) (s x), mul_assoc (s x) (f y z : G), fac]
  let N (x : Q) := {y | s x * s y ≠ s y * s x}
  have isolated (x : Q) : N x = ∅ ↔ x = 1 := by
    constructor
    · intro hempty
      have comm (y : Q) : s x * s y = s y * s x := by
        by_contra h
        exact (Set.eq_empty_iff_forall_notMem.mp hempty y) h
      rw [← hs x, ker]
      apply Subgroup.mem_center_iff.mpr
      intro g
      calc
        g * s x = ((coord g : G) * s (π g)) * s x := by rw [decomp]
        _ = s x * ((coord g : G) * s (π g)) := by
          rw [mul_assoc, ← comm (π g), ← mul_assoc, ← central (coord g) (s x), mul_assoc]
        _ = s x * g := by rw [decomp]
    · rintro rfl
      simp [N, hs1]
  have es (x y : Q) : e (s x * s y) = (f x y, x * y) := by
    exact Prod.ext rfl (by change π (s x * s y) = _; rw [map_mul, hs, hs])
  refine ⟨Subgroup.center G, inferInstance, N, f, ⟨table, isolated, ?_⟩, e, ?_⟩
  · intro x y
    change (s x * s y ≠ s y * s x) ↔ _
    rw [Ne, ← e.injective.eq_iff, es, es, Prod.mk.injEq, and_comm]
  · have law (p q : (Subgroup.center G) × Q) :
        e.symm p * e.symm q = e.symm (p.1 * q.1 * f p.2 q.2, p.2 * q.2) := by
      change ((p.1 : G) * s p.2) * ((q.1 : G) * s q.2) =
        ((p.1 : G) * (q.1 : G) * (f p.2 q.2 : G)) * s (p.2 * q.2)
      rw [← mul_assoc _ (q.1 : G), mul_assoc (p.1 : G) (s p.2), central,
          ← mul_assoc (p.1 : G) (q.1 : G), mul_assoc _ (s p.2),
          mul_assoc _ (f p.2 q.2 : G), fac]
    intro g h
    apply e.symm.injective
    simpa only [e.symm_apply_apply] using law (e g) (e h)

/-- Extract the relative noncommutation graph and its normalized factor set. -/
theorem extract (G : Type u) [Group G] :
    ∃ (Q A : Type u) (_ : Group Q) (_ : CommGroup A) (N : Q → Set Q) (f : Q → Q → A),
      Fits N f ∧ Model G f := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  have surj : Function.Surjective π := QuotientGroup.mk'_surjective _
  choose t ht using surj
  let s (x : G ⧸ Subgroup.center G) := if x = 1 then 1 else t x
  have hs (x : G ⧸ Subgroup.center G) : π (s x) = x := by
    by_cases hx : x = 1
    · simp [s, hx]
    · simp [s, hx, ht]
  obtain ⟨A, ca, N, f, h⟩ :=
    fromSection π (QuotientGroup.ker_mk' _) s hs (by simp [s])
  exact ⟨G ⧸ Subgroup.center G, A, inferInstance, ca, N, f, h⟩

end K62

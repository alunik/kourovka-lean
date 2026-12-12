import K1252.Walk

/-!
Orbit restriction and transport along a finite complement of a spanning tree.
For a fixed ordinary group word, the exceptional set of starting points is finite.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Holland
open Set

variable {ι D : Type} [LinearOrder D] (X : ι → Perm D)

private theorem finite_preimage (w : FreeGroup ι) {A : Set D}
    (h : A.Finite) : {v | walk X v w ∈ A}.Finite := by
  let f := fun v => walk X v w
  have hi : Function.Injective f := (FreeGroup.lift X w).unop.injective
  exact h.preimage (f := f) hi.injOn

/-- A tree coordinate map is equivariant away from finitely many vertices for each word. -/
theorem transport_cofinite (r : D → FreeGroup ι)
    (hf : {e : D × ι | r e.1 * FreeGroup.of e.2 ≠ r (act e.1 (X e.2))}.Finite)
    (w : FreeGroup ι) : {v | r (walk X v w) ≠ r v * w}.Finite := by
  refine FreeGroup.induction_on w (motive := fun u =>
    {v | r (walk X v u) ≠ r v * u}.Finite) ?_ ?_ ?_ ?_
  · simp
  · intro i
    refine (hf.image Prod.fst).subset ?_
    intro v hv
    refine ⟨(v,i), ?_, rfl⟩
    intro ht
    apply hv
    rw [walk_of]
    exact (show r v * FreeGroup.of i = r (act v (X i)) from ht).symm
  · intro i ha
    let a : FreeGroup ι := FreeGroup.of i
    refine (finite_preimage X a⁻¹ ha).subset ?_
    intro v hv h
    change r (walk X (walk X v a⁻¹) a) = r (walk X v a⁻¹) * a at h
    rw [← walk_mul, inv_mul_cancel, walk_one] at h
    exact hv (eq_mul_inv_iff_mul_eq.mpr h.symm)
  · intro a b ha hb
    refine (ha.union (finite_preimage X a hb)).subset ?_
    intro v hv
    by_contra hn
    have h₁ : r (walk X v a) = r v * a :=
      Classical.byContradiction fun h => hn (Or.inl h)
    have h₂ : r (walk X (walk X v a) b) = r (walk X v a) * b :=
      Classical.byContradiction fun h => hn (Or.inr h)
    exact hv (by rw [walk_mul, h₂, h₁, mul_assoc])

theorem finite_fixed (r : D → FreeGroup ι)
    (hf : {e : D × ι | r e.1 * FreeGroup.of e.2 ≠ r (act e.1 (X e.2))}.Finite)
    {w : FreeGroup ι} (hw : w ≠ 1) : {v | walk X v w = v}.Finite := by
  refine (transport_cofinite X r hf w).subset ?_
  intro v hv h
  change walk X v w = v at hv
  rw [hv] at h
  exact hw (mul_left_cancel (h.symm.trans (mul_one (r v)).symm))

variable (p : D)

abbrev Orbit := Set.range (walk X p)

def origin : Orbit X p := ⟨p, 1, walk_one X p⟩

def follow (w : FreeGroup ι) (v : Orbit X p) : Orbit X p :=
  ⟨walk X v.val w, by
    obtain ⟨a,ha⟩ := v.property
    exact ⟨a * w, by rw [walk_mul, ha]⟩⟩

def restricted : FreeGroup ι →* Perm (Orbit X p) where
  toFun w := MulOpposite.op {
    toFun := follow X p w
    invFun := follow X p w⁻¹
    left_inv := fun v => Subtype.ext (by
      change walk X (walk X v.val w) w⁻¹ = v.val
      rw [← walk_mul, mul_inv_cancel, walk_one])
    right_inv := fun v => Subtype.ext (by
      change walk X (walk X v.val w⁻¹) w = v.val
      rw [← walk_mul, inv_mul_cancel, walk_one])
    map_rel_iff' := fun {x y} => walk_le X x.val y.val w }
  map_one' := perm_ext fun v => Subtype.ext (walk_one X v.val)
  map_mul' w u := perm_ext fun v => Subtype.ext (walk_mul X v.val w u)

def letters : ι → Perm (Orbit X p) := fun i => restricted X p (FreeGroup.of i)

theorem orbit_walk (v : Orbit X p) (w : FreeGroup ι) :
    (walk (letters X p) v w).val = walk X v.val w := by
  have he : FreeGroup.lift (letters X p) = restricted X p := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
    rfl
  rw [walk, he]
  rfl

theorem orbit_step (v : Orbit X p) (i : ι) :
    (act v (letters X p i)).val = act v.val (X i) := by
  simpa only [walk_of] using orbit_walk X p v (FreeGroup.of i)

theorem orbit_surjective : Function.Surjective (walk (letters X p) (origin X p)) := by
  intro v
  obtain ⟨w, hw⟩ := v.property
  refine ⟨w, Subtype.ext ?_⟩
  rw [orbit_walk]
  exact hw

theorem orbit_infinite (hfix : ∀ x, ¬ ∀ i, act x (X i) = x) :
    Infinite (Orbit X p) := by
  constructor
  intro hf
  have hn : (Set.univ : Set (Orbit X p)).Nonempty := ⟨origin X p, mem_univ _⟩
  obtain ⟨v, _, hv⟩ := Set.finite_univ.exists_maximal hn
  apply hfix v.val
  intro i
  have hle (u : Orbit X p) : u ≤ v := by
    rcases le_total u v with h|h
    · exact h
    · exact hv (Set.mem_univ u) h
  let g := letters X p i
  have he : act v g = v := by
    refine le_antisymm (hle _) ?_
    simpa only [act_cancel'] using (act_le (g := g)).mpr (hle (act v g⁻¹))
  exact (orbit_step X p v i).symm.trans (congrArg Subtype.val he)

end K1252.Holland

#print axioms K1252.Holland.finite_fixed
#print axioms K1252.Holland.orbit_infinite

import K814.Series

namespace K814

variable {G U : Type} [Group G] [Group U]

/-- Push the series down a surjection whose kernel is an initial segment.
Only the comparison with the new bottom level can change. -/
private theorem quotientSeries {R : G → G → Prop} (s : ISeries R) (f : G →* U)
    (sur : Function.Surjective f) (t : G) (ker : ∀ x, f x = 1 ↔ ¬ R t x) :
    ∃ p : U → U → Prop, ISeries p ∧
      ∀ x y, f y ≠ 1 → (p (f x) (f y) ↔ R x y) := by
  have low {x y : G} (hxy : R x y) (hy : f y = 1) : f x = 1 :=
    (ker x).mpr fun htx => (ker y).mp hy (s.trans htx hxy)
  have below {x y : G} (hx : f x = 1) (hy : f y ≠ 1) : R x y :=
    (s.total x y).resolve_right fun hyx => hy (low hyx hx)
  have same {x y : G} (hxy : f x = f y) (hy : f y ≠ 1) : R x y := by
    have hz : f (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    simpa using s.mul (below hz hy) (s.refl y)
  let p : U → U → Prop := fun u v => u = 1 ∨ ∃ x y, f x = u ∧ f y = v ∧ R x y
  have ev (x y : G) : p (f x) (f y) ↔ f x = 1 ∨ R x y := by
    constructor
    · rintro (hx | ⟨a, b, ha, hb, hab⟩)
      · exact Or.inl hx
      by_cases hx : f x = 1
      · exact Or.inl hx
      have hna : f a ≠ 1 := fun h => hx (ha.symm.trans h)
      have hny : f y ≠ 1 := fun h => hna (low hab (hb.trans h))
      exact Or.inr (s.trans (same ha.symm hna) (s.trans hab (same hb hny)))
    · rintro (hx | hxy)
      · exact Or.inl hx
      exact Or.inr ⟨x, y, rfl, rfl, hxy⟩
  refine ⟨p, ?_, ?_⟩
  · constructor
    · intro u
      obtain ⟨x, rfl⟩ := sur u
      exact (ev x x).mpr (Or.inr (s.refl x))
    · intro u v w huv hvw
      obtain ⟨x, rfl⟩ := sur u
      obtain ⟨y, rfl⟩ := sur v
      obtain ⟨z, rfl⟩ := sur w
      apply (ev x z).mpr
      rcases (ev x y).mp huv with hx | hxy
      · exact Or.inl hx
      rcases (ev y z).mp hvw with hy | hyz
      · exact Or.inl (low hxy hy)
      exact Or.inr (s.trans hxy hyz)
    · intro u v
      obtain ⟨x, rfl⟩ := sur u
      obtain ⟨y, rfl⟩ := sur v
      rcases s.total x y with h | h
      · exact Or.inl ((ev x y).mpr (Or.inr h))
      · exact Or.inr ((ev y x).mpr (Or.inr h))
    · intro u
      exact Or.inl rfl
    · intro u hu
      obtain ⟨x, rfl⟩ := sur u
      have h : p (f x) (f 1) := by rwa [map_one]
      exact ((ev x 1).mp h).elim id (fun h => low h (map_one f))
    · intro u v w huw hvw
      obtain ⟨x, rfl⟩ := sur u
      obtain ⟨y, rfl⟩ := sur v
      obtain ⟨z, rfl⟩ := sur w
      by_cases hx : f x = 1
      · rw [hx, one_mul]
        exact hvw
      by_cases hy : f y = 1
      · rw [hy, mul_one]
        exact huw
      rw [← map_mul]
      exact (ev _ _).mpr (Or.inr (s.mul (((ev x z).mp huw).resolve_left hx)
        (((ev y z).mp hvw).resolve_left hy)))
    · intro u
      obtain ⟨x, rfl⟩ := sur u
      rw [← map_inv]
      exact (ev _ _).mpr (Or.inr (s.inv x))
    · intro u n hn
      obtain ⟨x, rfl⟩ := sur u
      rw [← map_pow]
      exact (ev _ _).mpr (Or.inr (s.iso x n hn))
    · intro u v hu
      obtain ⟨x, rfl⟩ := sur u
      obtain ⟨y, rfl⟩ := sur v
      have hx : x ≠ 1 := fun h => hu ((congrArg f h).trans (map_one f))
      have hbad : ¬ p (f x) (f (x * y * x⁻¹ * y⁻¹)) :=
        fun h => s.central x y hx (((ev _ _).mp h).resolve_left hu)
      simpa only [map_mul, map_inv] using hbad
    · intro u v hu huv hvu
      obtain ⟨x, rfl⟩ := sur u
      obtain ⟨y, rfl⟩ := sur v
      have hx : x ≠ 1 := fun h => hu ((congrArg f h).trans (map_one f))
      have hxy := ((ev x y).mp huv).resolve_left hu
      have hv : f y ≠ 1 := fun hy => hu (low hxy hy)
      obtain ⟨m, n, hm, hn, hsmall⟩ :=
        s.rankOne x y hx hxy (((ev y x).mp hvu).resolve_left hv)
      refine ⟨m, n, hm, hn, ?_⟩
      have hbad : ¬ p (f x) (f (x ^ m * y ^ n)) :=
        fun h => hsmall (((ev _ _).mp h).resolve_left hu)
      simpa only [map_mul, map_zpow] using hbad
  · intro x y hy
    rw [ev]
    exact ⟨fun h => h.elim (fun hx => below hx hy) id, Or.inr⟩

/-- Kill all levels strictly below the level of `t`. Its image is central in
the quotient, and comparisons to any surviving level are unchanged. -/
theorem truncate {R : G → G → Prop} (s : ISeries R) (t : G) (ht : t ≠ 1) :
    ∃ (U : Type) (_ : Group U) (p : U → U → Prop) (f : G →* U),
      ISeries p ∧ (∀ x, f x = 1 ↔ ¬ R t x) ∧
      (∀ x y, f y ≠ 1 → (p (f x) (f y) ↔ R x y)) ∧ ∀ x, Commute (f t) (f x) := by
  let N : Subgroup G := {
    carrier := {x | ¬ R t x}
    one_mem' := fun h => ht (s.sep t h)
    mul_mem' := by
      intro x y hx hy h
      rcases s.total x y with hxy | hyx
      · exact hy (s.trans h (s.mul hxy (s.refl y)))
      · exact hx (s.trans h (s.mul (s.refl x) hyx))
    inv_mem' := fun {x} hx h => hx (s.trans h (s.inv x)) }
  have : N.Normal := by
    constructor
    intro x hx y
    change ¬ R t x at hx
    change ¬ R t (y * x * y⁻¹)
    intro h
    apply hx
    apply s.trans h
    by_cases hx' : x = 1
    · simp [hx',s.refl]
    have hl := (s.total _ _).resolve_right (s.central x y hx')
    have hh := s.mul (s.trans (s.inv _) hl) (s.refl x)
    rw [show (x*y*x⁻¹*y⁻¹)⁻¹*x = y*x*y⁻¹ by group] at hh
    exact hh
  let f : G →* G ⧸ N := QuotientGroup.mk' N
  have ker (x : G) : f x = 1 ↔ ¬ R t x := QuotientGroup.eq_one_iff (N := N) x
  obtain ⟨p, hp, he⟩ := quotientSeries s f (QuotientGroup.mk'_surjective N) t ker
  refine ⟨G ⧸ N, inferInstance, p, f, hp, ker, he, ?_⟩
  intro x
  have h := (ker _).mpr (s.central t x ht)
  simp only [map_mul, map_inv] at h
  change f t * f x = f x * f t
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

end K814

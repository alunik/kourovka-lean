import K814.Classic
import K814.Lex

/-!
The isolator of a normal subgroup in a locally nilpotent group is normal,
and its quotient is torsion free. Thus any comparison not witnessed by a
power in a normal closure can be excluded by a suitable series.
-/

namespace K814

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

/-- A commutator depends only on the two arguments modulo the center. -/
private theorem finiteCommutatorSet (G : Type) [Group G]
    [Finite (G ⧸ Subgroup.center G)] : Finite (commutatorSet G) := by
  let f := QuotientGroup.mk' (Subgroup.center G)
  obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective (Subgroup.center G)).hasRightInverse
  have first (x y : G) : ⁅r (f x), y⁆ = ⁅x, y⁆ := by
    let g := Subgroup.quotientCenterEmbedding (Subgroup.closure_univ (G := G))
    exact congrArg (fun q => (g q ⟨y, Set.mem_univ _⟩).val) (hr (f x))
  let F : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → commutatorSet G :=
    fun x => ⟨⁅r x.1, r x.2⁆, commutator_mem_commutatorSet _ _⟩
  apply Finite.of_surjective F
  rintro ⟨_, x, y, rfl⟩
  refine ⟨(f x, f y), Subtype.ext ?_⟩
  change ⁅r (f x), r (f y)⁆ = ⁅x, y⁆
  rw [first, ← commutatorElement_inv (r (f y)) x, first, commutatorElement_inv]

private theorem torsionGeneratorsMap (f : G →* H) (hf : Function.Surjective f)
    (hg : Subgroup.closure {x : G | IsOfFinOrder x} = ⊤) :
    Subgroup.closure {x : H | IsOfFinOrder x} = ⊤ := by
  apply top_unique
  rw [← Subgroup.map_top_of_surjective f hf, ← hg, MonoidHom.map_closure]
  apply Subgroup.closure_mono
  rintro _ ⟨x, hx, rfl⟩
  exact f.isOfFinOrder hx

/-- Induct modulo the center. Schur's theorem makes the commutator subgroup
finite, and the finitely generated abelianization is torsion. -/
private theorem finiteNilTorsionGenerated (G : Type) [Group G] [Group.IsNilpotent G] :
    Group.FG G → Subgroup.closure {x : G | IsOfFinOrder x} = ⊤ → Finite G := by
  apply @Group.nilpotent_center_quotient_ind _ G _ _
  · intro K _ _ _ _
    infer_instance
  · intro K _ _ ih fg gen
    let : Finite (K ⧸ Subgroup.center K) :=
      ih inferInstance (torsionGeneratorsMap _ (QuotientGroup.mk'_surjective _) gen)
    let : Finite (commutatorSet K) := finiteCommutatorSet K
    let f : K →* Abelianization K := Abelianization.of
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective (commutator K)
    let : Group.FG (Abelianization K) := Group.fg_of_surjective hf
    have tors : IsMulTorsion (Abelianization K) := by
      apply CommGroup.torsion_eq_top_iff.mp
      apply top_unique
      rw [← torsionGeneratorsMap f hf gen]
      exact (Subgroup.closure_le _).mpr fun _ hx => hx
    let : Finite (K ⧸ commutator K) :=
      CommGroup.finite_of_fg_isMulTorsion (Abelianization K) tors
    exact Finite.of_subgroup_quotient (commutator K)

private theorem torsionProduct
    (h : ∀ B : Subgroup G, B.FG → Group.IsNilpotent B)
    {x y : G} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) : IsOfFinOrder (x * y) := by
  let B := Subgroup.closure ({x,y} : Set G)
  have hB : B.FG := (Subgroup.fg_iff _).mpr ⟨{x,y}, rfl, by simp⟩
  let : Group.IsNilpotent B := h B hB
  let a : B := ⟨x, Subgroup.subset_closure (by simp)⟩
  let b : B := ⟨y, Subgroup.subset_closure (by simp)⟩
  have gen : Subgroup.closure {z : B | IsOfFinOrder z} = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    apply le_antisymm
    · exact (Subgroup.closure_le _).mpr (by rintro _ ⟨z,_,rfl⟩; exact z.property)
    · apply Subgroup.closure_mono
      rintro z (rfl | hz)
      · exact ⟨a, B.subtype_injective.isOfFinOrder_iff.mp hx, rfl⟩
      · obtain rfl : z = y := hz
        exact ⟨b, B.subtype_injective.isOfFinOrder_iff.mp hy, rfl⟩
  let : Finite B := finiteNilTorsionGenerated B hB gen
  exact B.subtype.isOfFinOrder (isOfFinOrder_of_finite (a * b))

theorem quotient_locally_nilpotent (h : LN G) (N : Subgroup G) [N.Normal] :
    ∀ B : Subgroup (G ⧸ N), B.FG → Group.IsNilpotent B := by
  intro B hB
  obtain ⟨S, hgen, hfin⟩ := (Subgroup.fg_iff _).mp hB
  let f := QuotientGroup.mk' N
  obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  let K := Subgroup.closure (r '' S)
  have hK : K.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, hfin.image r⟩
  let : Group.IsNilpotent K := h.2 K hK
  have he : K.map f = B := by
    change (Subgroup.closure (r '' S)).map f = B
    rw [MonoidHom.map_closure, Set.image_image]
    have hs : (fun x => f (r x)) = id := funext hr
    rw [hs, Set.image_id, hgen]
  rw [← he]
  exact Group.nilpotent_of_surjective _ (f.subgroupMap_surjective K)

/-- The quotient by an isolated normal subgroup remains in the class. -/
theorem isolated_quotient (h : LN G) (N : Subgroup G) [N.Normal]
    (iso : ∀ (x : G) (n : ℕ), 0 < n → x ^ n ∈ N → x ∈ N) : LN (G ⧸ N) := by
  refine ⟨isMulTorsionFree_iff_not_isOfFinOrder.mpr ?_, quotient_locally_nilpotent h N⟩
  intro a ha ht
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨n, hn, he⟩ := ht.exists_pow_eq_one
  rw [← map_pow] at he
  exact ha ((QuotientGroup.eq_one_iff x).mpr (iso x n hn ((QuotientGroup.eq_one_iff _).mp he)))

/-- The isolator of a normal subgroup, constructed by taking the preimage
of the finite-order elements in the quotient. -/
theorem normal_isolator (h : LN G) (N : Subgroup G) [N.Normal] :
    ∃ (K : Subgroup G) (_ : K.Normal), LN (G ⧸ K) ∧
      ∀ x : G, x ∈ K ↔ ∃ n : ℕ, 0 < n ∧ x ^ n ∈ N := by
  let f := QuotientGroup.mk' N
  let K : Subgroup G := {
    carrier := {x | IsOfFinOrder (f x)}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change IsOfFinOrder (f (x * y))
      rw [map_mul]
      exact torsionProduct (quotient_locally_nilpotent h N) hx hy
    inv_mem' := by
      intro x hx
      change IsOfFinOrder (f x⁻¹)
      rw [map_inv]
      exact IsOfFinOrder.inv hx }
  let kn : K.Normal := by
    constructor
    intro x hx g
    change IsOfFinOrder (f (g * x * g⁻¹))
    rw [map_mul, map_mul, map_inv]
    exact (MulAut.conj (f g)).toMonoidHom.isOfFinOrder (show IsOfFinOrder (f x) from hx)
  have mem (x : G) : x ∈ K ↔ ∃ n : ℕ, 0 < n ∧ x ^ n ∈ N := by
    change IsOfFinOrder (f x) ↔ _
    rw [isOfFinOrder_iff_pow_eq_one]
    constructor
    · rintro ⟨n, hn, he⟩
      rw [← map_pow] at he
      exact ⟨n, hn, (QuotientGroup.eq_one_iff _).mp he⟩
    · rintro ⟨n, hn, he⟩
      refine ⟨n, hn, ?_⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr he
  refine ⟨K, kn, isolated_quotient h K ?_, mem⟩
  intro x n hn hx
  obtain ⟨m, hm, hp⟩ := (mem _).mp hx
  exact (mem x).mpr ⟨n*m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩

theorem ISeries.of_R {r : G → G → Prop} (s : ISeries r) {x y : G} (h : R x y) : r x y := by
  let N : Subgroup G := {
    carrier := {z | r z y}
    one_mem' := s.bot y
    mul_mem' := fun h₁ h₂ => s.mul h₁ h₂
    inv_mem' := fun {z} hz => s.trans (s.inv z) hz }
  let : N.Normal := by
    constructor
    intro z hz g
    change r z y at hz
    change r (g * z * g⁻¹) y
    by_cases h1 : z = 1
    · simpa [h1] using s.bot y
    have hcomm := (s.total _ _).resolve_left (s.central z g h1)
    have hinv := s.trans (s.inv _) (s.trans hcomm hz)
    rw [show g * z * g⁻¹ = (z * g * z⁻¹ * g⁻¹)⁻¹ * z by group]
    exact s.mul hinv hz
  have bound : Subgroup.normalClosure ({y} : Set G) ≤ N :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (s.refl y))
  obtain ⟨n, hn, hx⟩ := h
  exact s.trans (s.iso x n hn) (bound hx)

/-- Uniqueness forces the comparison of every pair to be witnessed by
membership of some positive power in a normal closure. -/
theorem intrinsic_series (ex : SeriesExistence) {G : Type} [Group G] [Countable G]
    (h : LN G) (uniq : ∀ {r t : G → G → Prop}, ISeries r → ISeries t → r = t) :
    ISeries (R (G := G)) := by
  obtain ⟨r, s⟩ := ex h
  have he : r = R := by
    funext x y
    apply propext
    refine ⟨?_, s.of_R⟩
    intro hxy
    obtain ⟨K, kn, hK, mem⟩ := normal_isolator h (Subgroup.normalClosure ({y} : Set G))
    let : Countable (G ⧸ K) := (QuotientGroup.mk'_surjective K).countable
    obtain ⟨t, st⟩ := ex hK
    let f := QuotientGroup.mk' K
    have hy : f y = 1 := by
      apply (QuotientGroup.eq_one_iff y).mpr
      apply (mem y).mpr
      refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]
      exact Subgroup.subset_normalClosure (Set.mem_singleton y)
    have heq := uniq s (lex_series st s f (MonoidHom.id G) (fun _ _ hg => hg))
    rw [heq] at hxy
    have hfx : f x = 1 := by
      simp only [lexRel, ite_eq_left hy] at hxy
      exact hxy.1
    exact (mem x).mp ((QuotientGroup.eq_one_iff x).mp hfx)
  exact he ▸ s

end K814

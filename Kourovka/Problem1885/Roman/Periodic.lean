import Roman.Defs

/-! The periodic action lemma for finitely generated solvable groups. -/

namespace Roman

variable {G : Type*} [Group G]

/-- The left cosets of V meeting H are indexed by the corresponding quotient of H. -/
private theorem periodic_cosets (H V : Subgroup G) :
    ((QuotientGroup.mk : G → G ⧸ V) '' (H : Set G)).Finite ↔
      (V.subgroupOf H).FiniteIndex := by
  let f : H ⧸ V.subgroupOf H → G ⧸ V :=
    Quotient.lift (fun x : H => QuotientGroup.mk (x : G))
      (fun x y h => QuotientGroup.eq.mpr
        ((QuotientGroup.leftRel_apply (s := V.subgroupOf H) (x := x) (y := y)).mp h))
  have hf : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | _ x =>
      induction y using QuotientGroup.induction_on with
      | _ y =>
        change QuotientGroup.mk (s := V) (x : G) = QuotientGroup.mk (y : G) → _
        exact fun h => QuotientGroup.eq.mpr
          ((QuotientGroup.eq (s := V) (a := (x : G)) (b := (y : G))).mp h)
  have hr : Set.range f = (QuotientGroup.mk : G → G ⧸ V) '' (H : Set G) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with
      | _ x => exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨QuotientGroup.mk (⟨x, hx⟩ : H), rfl⟩
  rw [← hr, Set.finite_range_iff hf, Subgroup.finiteIndex_iff_finite_quotient]

open scoped IsMulCommutative in
private theorem periodic_abelian (D V : Subgroup G) [IsMulCommutative D] [Group.FG D]
    (h : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ V) :
    ((QuotientGroup.mk : G → G ⧸ V) '' (D : Set G)).Finite := by
  rw [periodic_cosets, Subgroup.finiteIndex_iff_finite_quotient]
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  induction x using QuotientGroup.induction_on with
  | _ d =>
    obtain ⟨n, hn, hd⟩ := h d
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    change (QuotientGroup.mk' (V.subgroupOf D) d) ^ n = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hd

/-- It is enough to control the V-translates of the coset of each monoid generator.
Append generators on the right, keeping one representative in the abelian subgroup. -/
private theorem periodic_reduce [Group.FG G] (A V : Subgroup G) [A.Normal]
    [IsMulCommutative A] [hAV : (A ⊔ V).FiniteIndex]
    (h : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ V)
    (orb : ∀ a ∈ A, ((fun v : G => QuotientGroup.mk (s := V) (v * a)) '' (V : Set G)).Finite) :
    V.FiniteIndex := by
  let B := A ⊔ V
  let q : G → G ⧸ V := QuotientGroup.mk
  have hB : B.FG := (Group.fg_iff_subgroup_fg B).mp inferInstance
  obtain ⟨s, hs, hsf⟩ := (Submonoid.fg_iff _).mp
    ((Subgroup.fg_iff_submonoid_fg B).mp hB)
  have hsB : ∀ x ∈ s, x ∈ B := by
    intro x hx
    change x ∈ B.toSubmonoid
    rw [← hs]
    exact Submonoid.subset_closure hx
  let X := ⋃ x ∈ s, (fun v : G => q (v * x)) '' (V : Set G)
  have hX : X.Finite := by
    apply hsf.biUnion
    intro x hx
    obtain ⟨a, ha, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hsB x hx)
    refine (orb a ha).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, hv, QuotientGroup.eq.mpr ?_⟩
    rwa [← mul_assoc v a u, inv_mul_cancel_left]
  have hXA : X ⊆ q '' (A : Set G) := by
    intro z hz
    obtain ⟨x, hx, v, hv, rfl⟩ := Set.mem_iUnion₂.mp hz
    have hvx : v * x ∈ A ⊔ V := B.mul_mem
      ((show V ≤ A ⊔ V from le_sup_right) hv) (hsB x hx)
    obtain ⟨a, ha, u, hu, he⟩ := Subgroup.mem_sup_of_normal_left.mp hvx
    refine ⟨a, ha, QuotientGroup.eq.mpr ?_⟩
    rwa [← he, inv_mul_cancel_left]
  obtain ⟨t, htA, htf, ht⟩ := hX.exists_subset_finite_image_eq hXA
  let D := Subgroup.closure t
  have hDA : D ≤ A := (Subgroup.closure_le A).mpr htA
  have : IsMulCommutative D := isMulCommutative_anti hDA
  have : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr
    ((Subgroup.fg_iff D).mpr ⟨t, rfl, htf⟩)
  have cover : ∀ b ∈ B, ∃ d ∈ D, ∃ v ∈ V, d * v = b := by
    intro b hb
    have hb' : b ∈ Submonoid.closure s := hs.symm ▸ (show b ∈ B.toSubmonoid from hb)
    clear hb
    induction hb' using Submonoid.closure_induction_right with
    | one => exact ⟨1, D.one_mem, 1, V.one_mem, one_mul _⟩
    | mul_right b _ x hx ih =>
      obtain ⟨d, hd, v, hv, rfl⟩ := ih
      have hxv : q (v * x) ∈ q '' t := by
        rw [ht]
        exact Set.mem_iUnion₂.mpr ⟨x, hx, v, hv, rfl⟩
      obtain ⟨a, ha, he⟩ := hxv
      exact ⟨d * a, D.mul_mem hd (Subgroup.subset_closure ha), a⁻¹ * (v * x),
        QuotientGroup.eq.mp he, by simp only [mul_assoc, mul_inv_cancel_left]⟩
  have hf : (V.subgroupOf B).FiniteIndex := by
    apply (periodic_cosets B V).mp
    refine (periodic_abelian D V h).subset ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨d, hd, v, hv, rfl⟩ := cover b hb
    exact ⟨d, hd, QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])⟩
  rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index (show V ≤ B from le_sup_right)]
  exact mul_ne_zero hf.index_ne_zero hAV.index_ne_zero

/-- Assume the periodic action lemma for G/A. The V-orbit of each coset aV with
a in A is finite. The stabilizer contains every power of av lying in V, for v in V. -/
private theorem periodic_orbit (A V : Subgroup G) [A.Normal] [IsMulCommutative A]
    (h : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ V)
    (ih : ∀ W : Subgroup (G ⧸ A),
      (∀ g : G ⧸ A, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ W) → W.FiniteIndex)
    (a : G) (ha : a ∈ A) :
    ((fun v : G => QuotientGroup.mk (s := V) (v * a)) '' (V : Set G)).Finite := by
  let π := QuotientGroup.mk' A
  let K := V ⊓ V.comap (MulAut.conj a⁻¹).toMonoidHom
  have memK (x : G) : x ∈ K ↔ x ∈ V ∧ a⁻¹ * x * a ∈ V := by
    change (x ∈ V ∧ (MulAut.conj a⁻¹) x ∈ V) ↔ _
    rw [MulAut.conj_apply, inv_inv]
  have hK : (K.map π).FiniteIndex := by
    apply ih
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A z
    obtain ⟨m, hm, hv⟩ := h g
    obtain ⟨n, hn, hu⟩ := h (a * g ^ m)
    refine ⟨m * n, Nat.mul_pos hm hn, (a * g ^ m) ^ n, (memK _).mpr ⟨hu, ?_⟩, ?_⟩
    · have e : a⁻¹ * (a * g ^ m) ^ n * a =
          g ^ m * (a * g ^ m) ^ n * (g ^ m)⁻¹ := by
        calc
          _ = a⁻¹ * ((a * g ^ m) ^ n * (a * g ^ m)) * (g ^ m)⁻¹ := by group
          _ = _ := by
            rw [← (Commute.self_pow (a * g ^ m) n).eq,
              ← mul_assoc a⁻¹ (a * g ^ m), inv_mul_cancel_left]
      rw [e]
      exact V.mul_mem (V.mul_mem hv hu) (V.inv_mem hv)
    · have ea : π a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
      change π ((a * g ^ m) ^ n) = π g ^ (m * n)
      rw [map_pow, map_mul, ea, one_mul, map_pow, pow_mul]
  let H := (K.map π).comap π
  have hH : H.FiniteIndex := inferInstance
  have hHA : H = K ⊔ A := by
    rw [show H = (K.map π).comap π from rfl, Subgroup.comap_map_eq]
    exact congrArg (K ⊔ ·) (QuotientGroup.ker_mk' A)
  let r : G → G ⧸ H := QuotientGroup.mk
  obtain ⟨T, hTV, hTf, ht⟩ := (Set.toFinite (r '' (V : Set G))).exists_subset_finite_image_eq
    (f := r) (s := (V : Set G)) (Set.Subset.refl _)
  refine (hTf.image (fun v : G => QuotientGroup.mk (s := V) (v * a))).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  have ht' : r v ∈ r '' T := by rw [ht]; exact ⟨v, hv, rfl⟩
  obtain ⟨w, hw, he⟩ := ht'
  refine ⟨w, hw, QuotientGroup.eq.mpr ?_⟩
  have hwv : w⁻¹ * v ∈ H := QuotientGroup.eq.mp he
  rw [hHA] at hwv
  obtain ⟨k, hk, c, hc, e⟩ := Subgroup.mem_sup_of_normal_right.mp hwv
  obtain ⟨hkV, hk'⟩ := (memK k).mp hk
  have hcV : c ∈ V := (V.mul_mem_cancel_left hkV).mp
    (e.symm ▸ V.mul_mem (V.inv_mem (hTV hw)) hv)
  have ee : (w * a)⁻¹ * (v * a) = a⁻¹ * k * a * c := by
    calc
      _ = a⁻¹ * (w⁻¹ * v) * a := by group
      _ = _ := by rw [← e, ← mul_assoc (a⁻¹) k c, mul_assoc (a⁻¹ * k) c a,
        setLike_mul_comm hc ha, ← mul_assoc]
  rw [ee]
  exact V.mul_mem hk' hcV

private theorem periodic_index_aux (n : ℕ) {G : Type*} [Group G] [Group.FG G]
    (hn : Subgroup.derivedSeries G n = ⊥) (V : Subgroup G)
    (h : ∀ g : G, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ V) : V.FiniteIndex := by
  induction n generalizing G with
  | zero =>
    have htop : (⊤ : Subgroup G) = ⊥ := hn
    have hV : V = ⊤ := top_unique (htop.symm ▸ (bot_le : (⊥ : Subgroup G) ≤ V))
    rw [hV]
    infer_instance
  | succ n ih =>
    let A := Subgroup.derivedSeries G n
    have : A.Normal := Subgroup.derivedSeries_normal G n
    have : IsMulCommutative A := (Subgroup.commutator_self_eq_bot_iff (H := A)).mp hn
    have hq : Subgroup.derivedSeries (G ⧸ A) n = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective A) n,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    let π := QuotientGroup.mk' A
    have : (V.map π).FiniteIndex := by
      apply ih hq
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A z
      obtain ⟨k, hk, hg⟩ := h g
      exact ⟨k, hk, g ^ k, hg, map_pow π g k⟩
    have : (A ⊔ V).FiniteIndex := by
      have he : (V.map π).comap π = A ⊔ V := by
        rw [Subgroup.comap_map_eq, sup_comm]
        exact congrArg (· ⊔ V) (QuotientGroup.ker_mk' A)
      rw [← he]
      infer_instance
    exact periodic_reduce A V h (periodic_orbit A V h (ih hq))

/-- A subgroup containing a positive power of every element of a finitely generated
solvable group has finite index. -/
theorem periodic_index {G : Type*} [Group G] [Group.FG G] [Group.IsSolvable G]
    (V : Subgroup G) (h : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ V) : V.FiniteIndex := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  exact periodic_index_aux n hn V h

end Roman

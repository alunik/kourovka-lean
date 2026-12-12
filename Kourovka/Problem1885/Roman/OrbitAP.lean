import Roman.Defs

/-! Infinite commuting rational sets contain infinite arithmetic progressions. -/

open scoped Pointwise IsMulCommutative

namespace Roman

variable {G : Type*} [Group G]

private theorem finite_star_of_torsion {s : Set G} (hs : s.Finite)
    (hc : s.Pairwise Commute) (ht : ∀ x ∈ s, IsOfFinOrder x) :
    (Submonoid.closure s : Set G).Finite := by
  let A := Subgroup.closure s
  let : Finite s := hs.to_subtype
  let : IsMulCommutative A := Subgroup.isMulCommutative_closure hc
  have ht' : ∀ x ∈ A, IsOfFinOrder x := by
    intro x hx
    change x ∈ Subgroup.closure s at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ht x hx
    | one => exact IsOfFinOrder.one
    | mul x y hx hy ix iy =>
      have hxy : Commute x y := setLike_mul_comm (s := A) hx hy
      exact hxy.isOfFinOrder_mul ix iy
    | inv _ _ ix => exact ix.inv
  have hA : Finite A :=
    CommGroup.finite_of_fg_isMulTorsion A fun x =>
      (A.subtype_injective.isOfFinOrder_iff).mp (ht' x x.property)
  have hle : Submonoid.closure s ≤ A.toSubmonoid :=
    Submonoid.closure_le.mpr Subgroup.subset_closure
  exact (Set.finite_coe_iff.mp (show Finite (A : Set G) from hA)).subset hle

private theorem star_commute {s : Set G} {u v : G}
    (hc : ∀ x ∈ Submonoid.closure s, ∀ y ∈ Submonoid.closure s,
      Commute (u * x * v) (u * y * v)) : s.Pairwise Commute := by
  intro x hx y hy _
  have h₀ := (Submonoid.closure s).one_mem
  have hx' := Submonoid.subset_closure hx
  have hy' := Submonoid.subset_closure hy
  have hxy : Commute ((u * 1 * v)⁻¹ * (u * x * v)) ((u * 1 * v)⁻¹ * (u * y * v)) :=
    ((hc _ h₀ _ h₀).inv_left.inv_right.mul_right (hc _ h₀ _ hy').inv_left).mul_left
      ((hc _ hx' _ h₀).inv_right.mul_right (hc _ hx' _ hy'))
  have he := (hxy.map (MulAut.conj v)).eq
  simp only [MulAut.conj_apply] at he
  group at he
  exact he

private theorem translated_ap {s : Set G} (hs : RatSet s) (u v : G)
    (hi : s.Infinite)
    (hc : ∀ x ∈ s, ∀ y ∈ s, Commute (u * x * v) (u * y * v)) :
    ∃ x d : G, Function.Injective (fun n : ℕ => d ^ n) ∧
      ∀ n : ℕ, ∃ z ∈ s, u * z * v = x * d ^ n := by
  induction hs generalizing u v with
  | finite hf => exact (hi hf).elim
  | @union s t _ _ is it =>
    rcases Set.infinite_union.mp hi with h | h
    · obtain ⟨x, d, hd, hP⟩ := is u v h
        (fun a ha b hb => hc a (.inl ha) b (.inl hb))
      refine ⟨x, d, hd, fun n => ?_⟩
      obtain ⟨z, hz, he⟩ := hP n
      exact ⟨z, .inl hz, he⟩
    · obtain ⟨x, d, hd, hP⟩ := it u v h
        (fun a ha b hb => hc a (.inr ha) b (.inr hb))
      refine ⟨x, d, hd, fun n => ?_⟩
      obtain ⟨z, hz, he⟩ := hP n
      exact ⟨z, .inr hz, he⟩
  | @mul s t _ _ is it =>
    obtain ⟨_, a, ha, b, hb, rfl⟩ := hi.nonempty
    by_cases hs : s.Finite
    · have ht : t.Infinite := fun ht => hi (hs.mul ht)
      have hct : ∀ x ∈ t, ∀ y ∈ t, Commute (u*a*x*v) (u*a*y*v) := by
        intro x hx y hy
        simpa only [mul_assoc] using hc _ (Set.mul_mem_mul ha hx) _ (Set.mul_mem_mul ha hy)
      obtain ⟨x, d, hd, hP⟩ := it (u*a) v ht hct
      refine ⟨x, d, hd, fun n => ?_⟩
      obtain ⟨z, hz, he⟩ := hP n
      exact ⟨a*z, Set.mul_mem_mul ha hz, by simpa only [mul_assoc] using he⟩
    · have hcs : ∀ x ∈ s, ∀ y ∈ s, Commute (u*x*(b*v)) (u*y*(b*v)) := by
        intro x hx y hy
        simpa only [mul_assoc] using hc _ (Set.mul_mem_mul hx hb) _ (Set.mul_mem_mul hy hb)
      obtain ⟨x, d, hd, hP⟩ := is u (b*v) hs hcs
      refine ⟨x, d, hd, fun n => ?_⟩
      obtain ⟨z, hz, he⟩ := hP n
      exact ⟨z*b, Set.mul_mem_mul hz hb, by simpa only [mul_assoc] using he⟩
  | @star s _ ih =>
    by_cases hf : s.Finite
    · obtain ⟨z, hz, hinf⟩ : ∃ z ∈ s, ¬ IsOfFinOrder z := by
        by_contra! h
        exact hi (finite_star_of_torsion hf (star_commute hc) h)
      let f := MulAut.conj v⁻¹
      refine ⟨u*v, f z, ?_, fun n => ⟨z^n,
        (Submonoid.closure s).pow_mem (Submonoid.subset_closure hz) n, ?_⟩⟩
      · intro i j he
        apply (injective_pow_iff_not_isOfFinOrder.mpr hinf)
        apply f.injective
        simpa only [map_pow] using he
      · rw [← map_pow]
        dsimp only [f, MulAut.conj_apply]
        group
    · obtain ⟨x, d, hd, hP⟩ := ih u v hf (fun a ha b hb =>
        hc a (Submonoid.subset_closure ha) b (Submonoid.subset_closure hb))
      refine ⟨x, d, hd, fun n => ?_⟩
      obtain ⟨z, hz, he⟩ := hP n
      exact ⟨z, Submonoid.subset_closure hz, he⟩

theorem rat_ap {s : Set G} (hs : RatSet s) (hi : s.Infinite)
    (hc : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    ∃ x d : G, Function.Injective (fun n : ℕ => d ^ n) ∧ ∀ n : ℕ, x * d ^ n ∈ s := by
  obtain ⟨x, d, hd, hP⟩ := translated_ap hs 1 1 hi (by simpa using hc)
  refine ⟨x, d, hd, fun n => ?_⟩
  obtain ⟨z, hz, he⟩ := hP n
  simpa using he ▸ (show 1 * z * 1 ∈ s by simpa using hz)

end Roman

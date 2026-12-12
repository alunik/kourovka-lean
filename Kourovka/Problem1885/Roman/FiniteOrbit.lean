import Roman.Periodic

/-! Periodic conjugation and abelian normal subgroups of solvable groups. -/

namespace Roman

/-- In a finitely generated solvable acting group, pointwise periodicity at a single
element suffices for finiteness of its conjugacy orbit. -/
theorem finite_conjugates {G Q : Type*} [Group G] [Group Q] [Group.FG G]
    [Group.IsSolvable G] (q : G →* Q) (a : Q)
    (hp : ∀ g : G, ∃ n : ℕ, 0 < n ∧ Commute ((q g) ^ n) a) :
    (Set.range fun g : G => q g * a * (q g)⁻¹).Finite := by
  let V := (Subgroup.centralizer {a}).comap q
  have hV : V.FiniteIndex := by
    apply periodic_index V
    intro g
    obtain ⟨n, hn, hc⟩ := hp g
    refine ⟨n, hn, Subgroup.mem_comap.mpr ?_⟩
    rw [map_pow, Subgroup.mem_centralizer_singleton_iff]
    exact hc.eq
  let f : G ⧸ V → Q := fun x => q x.out * a * (q x.out)⁻¹
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V g
  have hc : Commute (q (v : G)) a :=
    Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp v.2)
  refine ⟨QuotientGroup.mk g, ?_⟩
  change q (QuotientGroup.mk (s := V) g).out * a *
    (q (QuotientGroup.mk (s := V) g).out)⁻¹ = _
  calc
    _ = q g * (q (v : G) * a * (q (v : G))⁻¹) * (q g)⁻¹ := by
      rw [hv, map_mul, mul_inv_rev]
      simp only [mul_assoc]
    _ = _ := by rw [hc.mul_inv_cancel]

/-- The last nontrivial term of the derived series is abelian and normal. -/
theorem exists_abnormal_layer {Q : Type*} [Group Q] [Group.IsSolvable Q] [Nontrivial Q] :
    ∃ A : Subgroup Q, A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := Q)
  induction n with
  | zero => exact (top_ne_bot (α := Subgroup Q) hn).elim
  | succ n ih =>
    by_cases h : Subgroup.derivedSeries Q n = ⊥
    · exact ih h
    · exact ⟨Subgroup.derivedSeries Q n, Subgroup.derivedSeries_normal Q n,
        Subgroup.commutator_self_eq_bot_iff.mp hn, h⟩

end Roman

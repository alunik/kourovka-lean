import K814.Classic

namespace K814

/-- The series used for amalgamation and for reading the resulting embedding
may be chosen independently. The controller forces the same restriction in both. -/
private theorem extend_between (am : Amalgamation) (co : Controllers)
    {G : Type} [Group G] [Countable G] (h : Closed G)
    {p q : G → G → Prop} (sp : ISeries p) (sq : ISeries q)
    {W : Type} [Group W] (hW : LN W) (r : W → W → Prop) (sr : ISeries r)
    (B : Subgroup W) (hB : B.FG) (A : Subgroup W) (hA : A.FG) (le : A ≤ B)
    (i : A →* G) (hi : Function.Injective i)
    (compat : ∀ x y : A, p (i x) (i y) ↔ r x.val y.val) :
    ∃ j : B →* G, Function.Injective j ∧
      (∀ x : A, j (Subgroup.inclusion le x) = i x) ∧
      ∀ x y : B, q (j x) (j y) ↔ r x.val y.val := by
  let : Group.FG A := hA
  let : Group.FG B := hB
  obtain ⟨U, _, fgU, k, hU, hk, ⟨u, su⟩, force⟩ :=
    co (hW.of_injective B.subtype B.subtype_injective) _ (sr.pull B.subtype B.subtype_injective)
  have : Countable U := by
    obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fgU
    exact hφ.countable
  let a := Subgroup.inclusion le
  obtain ⟨V, _, f, g, hV, hf, hg, agree⟩ :=
    am h.1 hU p u sp su i (k.comp a) hi (hk.comp (Subgroup.inclusion_injective le))
      (fun x y => (compat x y).trans (force u su (a x) (a y)).symm)
  obtain ⟨S, gen, fin⟩ := Group.fg_iff.mp (show Group.FG A from hA)
  obtain ⟨d, hd, fix⟩ := h.2 hV f hf g.range
    (Group.fg_of_surjective g.rangeRestrict_surjective) (i '' S) (fin.image i)
  let e := d.comp g.rangeRestrict
  have he : Function.Injective e := hd.comp (fun _ _ hxy => hg (congrArg Subtype.val hxy))
  have ei : (e.comp k).comp a = i := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro x hx
    exact fix (i x) ⟨x, hx, rfl⟩ (g.rangeRestrict (k (a x))) (agree x)
  exact ⟨e.comp k, he.comp hk, fun x => DFunLike.congr_fun ei x, force _ (sq.pull e he)⟩

theorem extends_of_classical (am : Amalgamation) (co : Controllers)
    {G : Type} [Group G] [Countable G] (h : Closed G) (s : ISeries (R (G := G))) :
    Extends G := by
  intro W _ hW r sr
  exact extend_between am co h s s hW r sr

theorem forces_unique (am : Amalgamation) (co : Controllers)
    {G : Type} [Group G] [Countable G] (h : Closed G) {r t : G → G → Prop}
    (s : ISeries r) (s' : ISeries t) : r = t := by
  funext x y
  apply propext
  let A := Subgroup.closure ({x, y} : Set G)
  have fg : A.FG := (Subgroup.fg_iff A).mpr ⟨{x, y}, rfl, (Set.finite_singleton y).insert x⟩
  obtain ⟨j, _, fix, hj⟩ := extend_between am co h s s' h.1 r s A fg A fg le_rfl
    A.subtype A.subtype_injective (fun _ _ => Iff.rfl)
  have hx : x ∈ A := Subgroup.subset_closure (by simp)
  have hy : y ∈ A := Subgroup.subset_closure (by simp)
  have eqx : j ⟨x, hx⟩ = x := fix ⟨x, hx⟩
  have eqy : j ⟨y, hy⟩ = y := fix ⟨y, hy⟩
  simpa only [eqx, eqy] using (hj ⟨x, hx⟩ ⟨y, hy⟩).symm

end K814

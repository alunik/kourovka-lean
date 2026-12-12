import K2148.SeparatorDef

/-!
# Metric properties of separating cosets

A forced crossing determines the unique coset at a given entrance distance.
If two sides starting at the same vertex both cross a later coset, a nearest
exit of an earlier one can be carried from the first side to the second.
-/

namespace K2148

variable {G : Type} [Group G] {H : Subgroup G} {U V : G ⧸ H} {a b c x y : G}

theorem At.smul (ha : At U a) (t : G) : At (t • U) (t * a) :=
  congrArg (fun W : G ⧸ H => t • W) ha

namespace Cay

variable {X Y : Cay G} {K : ℕ}

private theorem dist_smul_le (Y : Cay G) (t a : G) (U : G ⧸ H) :
    Y.dist (t * a) (t • U) ≤ Y.dist a U := by
  obtain ⟨x, hx, he⟩ := Y.nearest a U
  exact (Y.dist_le (t * a) (hx.smul t)).trans_eq ((Y.left t a x).trans he)

theorem dist_smul (Y : Cay G) (t a : G) (U : G ⧸ H) :
    Y.dist (t * a) (t • U) = Y.dist a U := by
  refine le_antisymm (dist_smul_le Y t a U) ?_
  simpa only [inv_mul_cancel_left, inv_smul_smul] using dist_smul_le Y t⁻¹ (t * a) (t • U)

theorem nearest_smul_iff (Y : Cay G) (t : G) :
    Y.Nearest (t * a) (t • U) (t * x) ↔ Y.Nearest a U x := by
  unfold Nearest
  rw [Y.left, Y.dist_smul]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => by simpa only [inv_mul_cancel_left, inv_smul_smul] using h.smul t⁻¹,
    fun h => h.smul t⟩

theorem Separator.smul (h : X.Separator Y K a b U) (t : G) :
    X.Separator Y K (t * a) (t * b) (t • U) := by
  rcases h with ⟨hne, ha, hb⟩ | ⟨x, y, hx, hy, he⟩
  · exact .inl ⟨fun h => hne (mul_left_cancel h), ha.smul t, hb.smul t⟩
  · exact .inr ⟨t * x, t * y, (Y.nearest_smul_iff t).mpr hx,
      (Y.nearest_smul_iff t).mpr hy, by rw [X.left]; exact he⟩

theorem separator_smul_iff (t : G) :
    X.Separator Y K (t * a) (t * b) (t • U) ↔ X.Separator Y K a b U :=
  ⟨fun h => by simpa only [inv_mul_cancel_left, inv_smul_smul] using h.smul t⁻¹,
   fun h => h.smul t⟩

theorem Separator.symm (h : X.Separator Y K a b U) : X.Separator Y K b a U := by
  rcases h with ⟨hne, ha, hb⟩ | ⟨x, y, hx, hy, he⟩
  · exact .inl ⟨hne.symm, hb, ha⟩
  · exact .inr ⟨y, x, hy, hx, by rw [X.symm]; exact he⟩

theorem Shortcuts.same (hs : X.Shortcuts Y H) (ha : At U a) (hb : At U b) :
    Y.d a b ≤ 1 := (hs a b).mpr (.inr (ha.trans hb.symm))

theorem Shortcuts.through (hs : X.Shortcuts Y H) (a b : G) (hx : At U x) :
    Y.d a b ≤ Y.d a x + 1 + Y.dist b U := by
  obtain ⟨y, hy, he⟩ := Y.nearest b U
  have h₁ := Y.tri a x b
  have h₂ := Y.tri x y b
  have h₃ := hs.same hx hy
  rw [Y.symm y b] at h₂
  omega

theorem Shortcuts.diameter (hs : X.Shortcuts Y H) (a b : G) (U : G ⧸ H) :
    Y.d a b ≤ Y.dist a U + 1 + Y.dist b U := by
  obtain ⟨x, hx, he⟩ := Y.nearest a U
  rw [← he]
  exact hs.through a b hx

theorem Forced.for_separator (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (h : X.Separator Y K a b U) :
    Y.Cross U a b ∧ ∀ z, Y.Between a b z → Y.d a z = Y.dist a U → At U z := by
  rcases h with ⟨hne, ha, hb⟩ | ⟨x, y, hx, hy, he⟩
  · have h₀ := Y.dist_zero.mpr ha
    have h₁ := Y.dist_zero.mpr hb
    constructor
    · unfold Cross
      have h₂ := hs.same ha hb
      have h₃ : Y.d a b ≠ 0 := fun h => hne (Y.sep h)
      omega
    · intro z _ hz
      rwa [← Y.sep (hz.trans h₀)]
  · exact hf U a b x y hx hy (by omega)

theorem Forced.cross (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (h : X.Separator Y K a b U) : Y.Cross U a b := (hf.for_separator hs h).1

theorem Forced.dist_injective (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hu : X.Separator Y K a b U) (hv : X.Separator Y K a b V)
    (he : Y.dist a U = Y.dist a V) : U = V := by
  have hc := hf.cross hs hu
  unfold Cross at hc
  obtain ⟨z, hz, hbt⟩ := Y.split a b (Y.dist a U) (by omega)
  have h₁ := (hf.for_separator hs hu).2 z hbt hz
  have h₂ := (hf.for_separator hs hv).2 z hbt (hz.trans he)
  exact h₁.symm.trans h₂

/-- Splicing at a later crossing transports any prescribed earlier exit.
Choose a vertex at the entrance distance of `V` on a geodesic through `y`.
Jump within `V` to a nearest point from `c`. The resulting upper bound
makes `y` nearest from `c` as well. -/
theorem Forced.splice (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hu : X.Separator Y K a b U) (hv : X.Separator Y K a b V)
    (hvc : Y.Cross V a c) (hlt : Y.dist a U < Y.dist a V)
    (hy : Y.Nearest b U y) : Y.Nearest c U y := by
  have hU := hf.cross hs hu
  have hV := hf.cross hs hv
  unfold Cross at hU hV hvc
  obtain ⟨x, hx, hdx⟩ := Y.nearest a U
  have hxy := hs.same hx hy.1
  have hay := Y.tri a x y
  have hyb := Y.tri a y b
  have hey : Y.d y b = Y.dist b U := (Y.symm y b).trans hy.2
  have he : Y.d a y = Y.dist a U + 1 := by omega
  obtain ⟨z, hdz, hbt⟩ := Y.split y b (Y.dist a V - Y.d a y) (by omega)
  have haz := Y.tri a y z
  have hzb := Y.tri a z b
  have hz : At V z :=
    (hf.for_separator hs hv).2 z (by unfold Between; omega) (by omega)
  have h₁ := hs.through y c hz
  have h₂ := hs.diameter a c U
  have h₃ := Y.dist_le c hy.1
  rw [Y.symm c y] at h₃
  exact ⟨hy.1, by rw [Y.symm c y]; omega⟩

theorem Forced.splice_iff (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hu : X.Separator Y K a b U) (hu' : X.Separator Y K a c U)
    (hv : X.Separator Y K a b V) (hv' : X.Separator Y K a c V)
    (hlt : Y.dist a U < Y.dist a V) (y : G) :
    Y.Nearest b U y ↔ Y.Nearest c U y :=
  ⟨hf.splice hs hu hv (hf.cross hs hv') hlt, hf.splice hs hu' hv' (hf.cross hs hv) hlt⟩

/-- If there is a later crossing, the earlier mark cannot be the
single-edge case. Its witnessing pair still gives a mark after splicing. -/
theorem Forced.transfer (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hu : X.Separator Y K a b U) (hv : X.Separator Y K a b V)
    (hvc : Y.Cross V a c) (hlt : Y.dist a U < Y.dist a V) :
    X.Separator Y K a c U := by
  have sp {y : G} (hy : Y.Nearest b U y) := hf.splice hs hu hv hvc hlt hy
  rcases hu with ⟨_, ha, hb⟩ | ⟨x, y, hx, hy, hxy⟩
  · have h₁ := hf.cross hs hv
    unfold Cross at h₁
    have h₂ := hs.same ha hb
    omega
  · exact .inr ⟨x, y, hx, sp hy, hxy⟩

/-- Apart from the one-edge case, an unpaired mark on a side forces
a crossing in at least one of the other two sides. -/
theorem Forced.other (hf : X.Forced Y H K) (hs : X.Shortcuts Y H)
    (hu : X.Separator Y K a b U) (hd : 1 < Y.d a b) (c : G) :
    Y.Cross U a c ∨ Y.Cross U b c := by
  rcases hu with ⟨_, ha, hb⟩ | ⟨x, y, hx, hy, hxy⟩
  · exact (hd.not_ge (hs.same ha hb)).elim
  · obtain ⟨z, hz⟩ := Y.nearest c U
    have h := X.tri x z y
    rw [X.symm z y] at h
    by_cases he : K < X.d x z
    · exact .inl (hf _ _ _ _ _ hx hz he).1
    · exact .inr (hf _ _ _ _ _ hy hz (by omega)).1

end K2148.Cay

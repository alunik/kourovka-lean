import K55.LaurentDiff

/-! Refining a unipotent filtration by saturated cyclic factors. -/

noncomputable section
namespace K55.Laurent

variable {A ι : Type} [CommGroup A]

def fixed (σ : ι → MulAut A) : Subgroup A where
  carrier := {a | ∀ i, σ i a = a}
  one_mem' := fun i => map_one (σ i)
  mul_mem' := by
    intro a b ha hb i
    rw [map_mul, ha i, hb i]
  inv_mem' := by
    intro a ha i
    rw [map_inv, ha i]

theorem mem_fixed {σ : ι → MulAut A} {a : A} : a ∈ fixed σ ↔ ∀ i, σ i a = a := Iff.rfl

/-- The quotient at each step is infinite cyclic. -/
inductive Flag (σ : ι → MulAut A) : Subgroup A → Prop
  | base : Flag σ (fixed σ)
  | step {V W : Subgroup A} (prev : Flag σ V) (t : A) (ht : t ∉ V)
      (hs : V.PowSaturated) (hd : ∀ i, σ i t / t ∈ V)
      (hw : ∀ a : A, a ∈ W ↔ ∃ n : ℤ, a / t ^ n ∈ V) : Flag σ W

private theorem detect [Group.FG A] (x : A) (hx : ¬ IsOfFinOrder x) :
    ∃ χ : A →* Multiplicative ℤ, χ x ≠ 1 := by
  classical
  obtain ⟨ι, J, iι, iJ, p, hp, e, ⟨E⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  have hnz (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  by_contra! h
  have he : (E x).1 = 1 := by
    funext j
    exact h {
      toFun y := (E y).1 j
      map_one' := by simp
      map_mul' := by intros; simp }
  apply hx
  obtain ⟨n, hn, hn'⟩ := (isOfFinOrder_of_finite (E x).2).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, E.injective ?_⟩
  rw [map_pow, map_one]
  exact Prod.ext (by rw [Prod.pow_fst, he, one_pow]; rfl) hn'

private theorem cyclic_line [Group.FG A] [IsMulTorsionFree A] (x : A) (hx : x ≠ 1) :
    ∃ t : A, t ≠ 1 ∧ (Subgroup.zpowers t).PowSaturated ∧
      ∃ n : ℕ, 0 < n ∧ t ^ n ∈ Subgroup.zpowers x := by
  let U := Subgroup.zpowers x
  let V := (CommGroup.torsion (A ⧸ U)).comap (QuotientGroup.mk' U)
  have hv (a : A) : a ∈ V ↔ ∃ n : ℕ, 0 < n ∧ a ^ n ∈ U := by
    change IsOfFinOrder (QuotientGroup.mk' U a) ↔ _
    rw [isOfFinOrder_iff_pow_eq_one]
    simp only [← map_pow]
    exact exists_congr fun n => and_congr_right fun _ => QuotientGroup.eq_one_iff _
  have hsat : V.PowSaturated := by
    intro n a ha
    by_cases hn : n = 0
    · exact Or.inl hn
    obtain ⟨k, hk, h⟩ := (hv _).mp ha
    exact Or.inr ((hv _).mpr ⟨n*k, mul_pos (Nat.pos_of_ne_zero hn) hk, by rw [pow_mul]; exact h⟩)
  obtain ⟨χ, hχ⟩ := detect x (not_isOfFinOrder_of_isMulTorsionFree hx)
  have hi : Function.Injective (χ.comp V.subtype) := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨k, hk, j, hj⟩ := (hv _).mp a.property
    change χ a.val = 1 at ha
    change x ^ j = a.val ^ k at hj
    have he := congrArg χ hj
    rw [map_zpow, map_pow, ha, one_pow] at he
    have hj0 : j = 0 := by
      by_contra hj'
      exact not_isOfFinOrder_of_isMulTorsionFree hχ
        (isOfFinOrder_iff_zpow_eq_one.mpr ⟨j, hj', he⟩)
    rw [hj0, zpow_zero] at hj
    exact Subtype.ext ((isOfFinOrder_iff_eq_one a.val).mp
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hj.symm⟩))
  obtain ⟨t, ht⟩ := V.isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_injective _ hi)
  have hxv : x ∈ V := (hv x).mpr ⟨1, Nat.one_pos, by
    rw [pow_one]; exact Subgroup.mem_zpowers x⟩
  refine ⟨t, ?_, ht.symm ▸ hsat, (hv t).mp (ht ▸ Subgroup.mem_zpowers t)⟩
  intro h
  rw [← ht, h] at hxv
  obtain ⟨k,hk⟩ := hxv
  exact hx (hk.symm.trans (one_zpow k))

theorem wellFounded_subgroup (A : Type) [CommGroup A] [Group.FG A] :
    WellFoundedGT (Subgroup A) := by
  have hfin : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let f : Subgroup A → Submodule ℤ (Additive A) := fun V => V.toAddSubgroup.toIntSubmodule
  have hf : StrictMono f := fun _ _ h => ⟨h.le, h.not_ge⟩
  exact hf.wellFoundedGT

variable {σ : ι → MulAut A} {V W : Subgroup A}

theorem Flag.fixed_le (h : Flag σ V) : fixed σ ≤ V := by
  induction h with
  | base => exact le_rfl
  | step _ _ _ _ _ hw ih =>
    intro a ha
    exact (hw a).mpr ⟨0, by simpa using ih ha⟩

theorem Flag.stable (h : Flag σ V) (i : ι) {u : A} (hu : u ∈ V) : σ i u ∈ V := by
  induction h generalizing u with
  | base => rwa [mem_fixed.mp hu i]
  | @step V W _ t _ _ hd hw ih =>
    obtain ⟨n, hn⟩ := (hw _).mp hu
    have h₁ := ih hn
    have h₂ := V.zpow_mem (hd i) n
    rw [map_div, map_zpow] at h₁
    rw [div_zpow] at h₂
    exact (hw _).mpr ⟨n, by simpa only [div_mul_div_cancel] using V.mul_mem h₁ h₂⟩

private theorem find_next {d : ℕ} {a : A} (hs : V.PowSaturated)
    (hst : ∀ i : ι, ∀ a ∈ W, σ i a ∈ W) (ha : a ∈ W) (ha' : a ∉ V)
    (hd : diff σ IsOfFinOrder d a) :
    ∃ x ∈ W, x ∉ V ∧ ∀ i, σ i x / x ∈ V := by
  induction d generalizing a with
  | zero =>
    obtain ⟨j, hj, he⟩ := (show IsOfFinOrder a from hd).exists_pow_eq_one
    exact (ha' ((hs (he.symm ▸ V.one_mem : a ^ j ∈ V)).resolve_left hj.ne')).elim
  | succ d ih =>
    by_cases h : ∀ i, σ i a / a ∈ V
    · exact ⟨a, ha, ha', h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ih (W.div_mem (hst i a ha) ha) hi (hd i)

private theorem enlarge [Group.FG A] (hv : Flag σ V) (hs : V.PowSaturated)
    (hw : W.PowSaturated) (hle : V ≤ W)
    {x : A} (hx : x ∈ W) (hxv : x ∉ V) (hd : ∀ i, σ i x / x ∈ V) :
    ∃ D : Subgroup A, Flag σ D ∧ D.PowSaturated ∧ D ≤ W ∧ V < D := by
  let q := QuotientGroup.mk' V
  have hq (a : A) : q a = 1 ↔ a ∈ V := QuotientGroup.eq_one_iff a
  have hdiv (a b : A) : q a = q b ↔ a / b ∈ V := by
    rw [← hq, map_div, div_eq_one]
  have htf : IsMulTorsionFree (A ⧸ V) := by
    apply IsMulTorsionFree.of_not_isOfFinOrder
    intro a ha h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective V a
    obtain ⟨n, hn, hu⟩ := h.exists_pow_eq_one
    exact ha ((hq u).mpr ((hs ((hq (u^n)).mp (by rw [map_pow]; exact hu))).resolve_left hn.ne'))
  obtain ⟨t', ht', hs', n, hn, j, hj⟩ := cyclic_line (q x) (mt (hq x).mp hxv)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective V t'
  change q x ^ j = q t ^ n at hj
  rw [← map_zpow, ← map_pow] at hj
  have he := (hdiv _ _).mp hj.symm
  have htw : t ∈ W := (hw (show t ^ n ∈ W from by
    simpa only [div_mul_cancel] using W.mul_mem (hle he) (W.zpow_mem hx j))).resolve_left hn.ne'
  have hdt (i : ι) : σ i t / t ∈ V := by
    have h₁ := V.div_mem (hv.stable i he) he
    have h₂ := V.zpow_mem (hd i) j
    rw [map_div, map_pow, map_zpow] at h₁
    rw [div_zpow] at h₂
    apply Or.resolve_left (hs (n := n) ?_) hn.ne'
    rw [div_pow]
    rw [div_div_div_comm] at h₁
    simpa only [div_mul_cancel] using! V.mul_mem h₁ h₂
  let D := (Subgroup.zpowers (q t)).comap q
  have hD (a : A) : a ∈ D ↔ ∃ k : ℤ, a / t ^ k ∈ V := by
    change q a ∈ Subgroup.zpowers (q t) ↔ _
    rw [Subgroup.mem_zpowers_iff]
    exact exists_congr fun k => by rw [← hdiv, map_zpow, eq_comm]
  refine ⟨D, .step hv t (mt (hq t).mpr ht') hs hdt hD, ?_, ?_, ?_⟩
  · intro k a ha
    change q (a ^ k) ∈ Subgroup.zpowers (q t) at ha
    rw [map_pow] at ha
    exact hs' ha
  · intro a ha
    obtain ⟨k,hk⟩ := (hD a).mp ha
    simpa only [div_mul_cancel] using W.mul_mem (hle hk) (W.zpow_mem htw k)
  · exact ⟨fun a ha => (hD a).mpr ⟨0, by simpa using ha⟩,
      fun h => ht' ((hq t).mpr (h (show t ∈ D from Subgroup.mem_zpowers (q t))))⟩

/-- A common unipotent difference bound and pure fixed subgroup suffice to
build the integral flag, also inside any stable saturated intermediate subgroup. -/
theorem flag_of_diff [Group.FG A] (hs : (fixed σ).PowSaturated)
    (hw : W.PowSaturated) (hle : fixed σ ≤ W)
    (hst : ∀ i : ι, ∀ a ∈ W, σ i a ∈ W)
    {d : ℕ} (hd : ∀ a ∈ W, diff σ IsOfFinOrder d a) : Flag σ W := by
  have := wellFounded_subgroup A
  let S : Set (Subgroup A) := {V | Flag σ V ∧ V.PowSaturated ∧ V ≤ W}
  obtain ⟨V, ⟨hv, hvs, hvw⟩, hm⟩ := wellFounded_gt.has_min S ⟨fixed σ, .base, hs, hle⟩
  suffices W ≤ V by rwa [le_antisymm this hvw]
  intro a ha
  by_contra ha'
  obtain ⟨x, hx, hx', hdx⟩ := find_next hvs hst ha ha' (hd a ha)
  obtain ⟨D, hf, hds, hdw, hlt⟩ := enlarge hv hvs hw hvw hx hx' hdx
  exact hm D ⟨hf, hds, hdw⟩ hlt

end K55.Laurent

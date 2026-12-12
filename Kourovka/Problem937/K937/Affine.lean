import Mathlib

/-!
# The affine construction

An action of a compact locally finite nonsoluble group on a locally compact
normed field produces the counterexample. The obstruction to residual
solubility is the translation by one.
-/

noncomputable section

open Group Set

namespace K937

universe v

section Construction

variable {F P : Type} [NontriviallyNormedField F] [Group P]

/-- Parameters of the transformations `x ↦ b + a * ρ p x`. -/
def Aff (_ρ : P →* (F ≃+* F)) := F × Fˣ × P

namespace Aff

variable (ρ : P →* (F ≃+* F))

def mk (b : F) (a : Fˣ) (p : P) : Aff ρ := (b, a, p)

def act (p : P) (a : Fˣ) : Fˣ :=
  Units.map (ρ p).toRingHom.toMonoidHom a

@[simp] lemma act_val (p : P) (a : Fˣ) : (act ρ p a : F) = ρ p a := rfl

variable {ρ}

def b (g : Aff ρ) : F := Prod.fst g
def a (g : Aff ρ) : Fˣ := Prod.fst (Prod.snd g)
def p (g : Aff ρ) : P := Prod.snd (Prod.snd g)

@[simp] lemma mk_b (x : F) (u : Fˣ) (q : P) : (mk ρ x u q).b = x := rfl
@[simp] lemma mk_a (x : F) (u : Fˣ) (q : P) : (mk ρ x u q).a = u := rfl
@[simp] lemma mk_p (x : F) (u : Fˣ) (q : P) : (mk ρ x u q).p = q := rfl

lemma ext {g h : Aff ρ} (hb : g.b = h.b) (ha : (g.a : F) = h.a)
    (hp : g.p = h.p) : g = h :=
  Prod.ext hb (Prod.ext (Units.ext ha) hp)

instance : One (Aff ρ) := ⟨mk ρ 0 1 1⟩
instance : Mul (Aff ρ) :=
  ⟨fun g h => mk ρ (g.b + (g.a : F) * ρ g.p h.b) (g.a * act ρ g.p h.a) (g.p * h.p)⟩
instance : Inv (Aff ρ) :=
  ⟨fun g => mk ρ (-(act ρ g.p⁻¹ g.a⁻¹ : F) * ρ g.p⁻¹ g.b)
    (act ρ g.p⁻¹ g.a⁻¹) g.p⁻¹⟩

@[simp] lemma one_b : (1 : Aff ρ).b = 0 := rfl
@[simp] lemma one_a : (1 : Aff ρ).a = 1 := rfl
@[simp] lemma one_p : (1 : Aff ρ).p = 1 := rfl
@[simp] lemma mul_b (g h : Aff ρ) : (g * h).b = g.b + (g.a : F) * ρ g.p h.b := rfl
@[simp] lemma mul_a (g h : Aff ρ) : (g * h).a = g.a * act ρ g.p h.a := rfl
@[simp] lemma mul_p (g h : Aff ρ) : (g * h).p = g.p * h.p := rfl
@[simp] lemma inv_b (g : Aff ρ) :
    g⁻¹.b = -(act ρ g.p⁻¹ g.a⁻¹ : F) * ρ g.p⁻¹ g.b := rfl
@[simp] lemma inv_a (g : Aff ρ) : g⁻¹.a = act ρ g.p⁻¹ g.a⁻¹ := rfl
@[simp] lemma inv_p (g : Aff ρ) : g⁻¹.p = g.p⁻¹ := rfl

instance : Group (Aff ρ) where
  mul_assoc g h k := by
    apply ext <;> simp [mul_add, add_assoc, mul_assoc]
  one_mul g := by apply ext <;> simp
  mul_one g := by apply ext <;> simp
  inv_mul_cancel g := by
    apply ext
    · simp
    · simp only [mul_a, inv_a, inv_p, Units.val_mul, act_val, ← map_mul]
      simp
    · simp

variable (ρ)

def tr (x : F) : Aff ρ := mk ρ x 1 1

def dil : Fˣ →* Aff ρ where
  toFun u := mk ρ 0 u 1
  map_one' := rfl
  map_mul' u w := by apply ext <;> simp

def aut : P →* Aff ρ where
  toFun q := mk ρ 0 1 q
  map_one' := rfl
  map_mul' q r := by apply ext <;> simp

def proj : Aff ρ →* P where
  toFun g := g.p
  map_one' := rfl
  map_mul' _ _ := rfl

lemma tr_add (x y : F) : tr ρ (x + y) = tr ρ x * tr ρ y := by
  apply ext <;> simp [tr]

lemma dil_tr (u : Fˣ) (x : F) :
    dil ρ u * tr ρ x = tr ρ ((u : F) * x) * dil ρ u := by
  apply ext <;> simp [dil, tr]

lemma aut_tr (q : P) (x : F) :
    aut ρ q * tr ρ x = tr ρ (ρ q x) * aut ρ q := by
  apply ext <;> simp [aut, tr]

lemma decompose (g : Aff ρ) : g = tr ρ g.b * dil ρ g.a * aut ρ g.p := by
  apply ext <;> simp [tr, dil, aut]

/-- A homomorphism retaining the translation by one distinguishes every
two translations, and hence distinguishes the field automorphisms. -/
lemma killed (hinj : Function.Injective ρ) (hns : ¬ Group.IsSolvable P)
    (Q : Type v) [Group Q] [Group.IsSolvable Q] (f : Aff ρ →* Q) :
    f (tr ρ 1) = 1 := by
  by_contra h
  have ht : Function.Injective (fun x => f (tr ρ x)) := by
    intro x y hxy
    by_contra hne
    let u := Units.mk0 (x - y) (sub_ne_zero.mpr hne)
    have hw : f (tr ρ (u : F)) = 1 := by
      apply mul_right_cancel (b := f (tr ρ y))
      rw [one_mul, ← map_mul, ← tr_add, show (u : F) = x - y from rfl, sub_add_cancel]
      exact hxy
    have hh := congrArg f (dil_tr ρ u 1)
    rw [map_mul, map_mul, mul_one, hw, one_mul] at hh
    exact h (mul_left_cancel (hh.trans (mul_one _).symm))
  apply hns
  apply Group.isSolvable_of_isSolvable_injective (f := f.comp (aut ρ))
  intro q r heq
  change f (aut ρ q) = f (aut ρ r) at heq
  apply hinj
  apply RingEquiv.ext
  intro x
  apply ht
  apply mul_right_cancel (b := f (aut ρ r))
  change f (tr ρ (ρ q x)) * _ = f (tr ρ (ρ r x)) * _
  rw [← heq, ← map_mul, ← aut_tr, map_mul, heq, ← map_mul, aut_tr, map_mul]

private lemma extension {A B : Type} [Group A] [Group B] (g : A →* B)
    [Group.IsSolvable B] (hk : Group.IsSolvable g.ker) : Group.IsSolvable A := by
  apply Group.isSolvable_of_ker_le_range g.ker.subtype g
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

def scale : (proj ρ).ker →* Fˣ where
  toFun g := g.val.a
  map_one' := rfl
  map_mul' g h := by
    have hg : g.val.p = 1 := g.property
    change (g.val * h.val).a = g.val.a * h.val.a
    apply Units.ext
    simp [hg]

lemma solvable_kernel : Group.IsSolvable (proj ρ).ker := by
  apply extension (scale ρ)
  apply Group.isSolvable_of_comm
  intro g h
  have gp : g.val.val.p = 1 := g.val.property
  have hp : h.val.val.p = 1 := h.val.property
  have ga : g.val.val.a = 1 := g.property
  have ha : h.val.val.a = 1 := h.property
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val * h.val.val = h.val.val * g.val.val
  apply ext <;> simp [gp, hp, ga, ha, add_comm]

lemma solvable_of_image (H : Subgroup (Aff ρ)) (hm : Group.IsSolvable (H.map (proj ρ))) :
    Group.IsSolvable H := by
  apply extension ((proj ρ).subgroupMap H)
  let K := ((proj ρ).subgroupMap H).ker
  let i : K →* (proj ρ).ker :=
    (H.subtype.comp K.subtype).codRestrict _ (fun x => by
      have hx : (proj ρ).subgroupMap H x.val = 1 := x.property
      exact congrArg Subtype.val hx)
  have := solvable_kernel ρ
  apply Group.isSolvable_of_isSolvable_injective (f := i)
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : (proj ρ).ker => z.val) h))

variable [TopologicalSpace P]

instance : TopologicalSpace (Aff ρ) :=
  inferInstanceAs (TopologicalSpace (F × Fˣ × P))

instance [T2Space P] : T2Space (Aff ρ) :=
  inferInstanceAs (T2Space (F × Fˣ × P))

instance [ProperSpace F] [LocallyCompactSpace P] : LocallyCompactSpace (Aff ρ) :=
  inferInstanceAs (LocallyCompactSpace (F × Fˣ × P))

lemma continuous_b : Continuous (b : Aff ρ → F) :=
  continuous_fst (Y := Fˣ × P)

lemma continuous_a : Continuous (a : Aff ρ → Fˣ) :=
  (continuous_snd (X := F) (Y := Fˣ × P)).fst

lemma continuous_p : Continuous (p : Aff ρ → P) :=
  (continuous_snd (X := F) (Y := Fˣ × P)).snd

lemma continuous_mk {X : Type} [TopologicalSpace X] {b : X → F} {a : X → Fˣ} {p : X → P}
    (hb : Continuous b) (ha : Continuous a) (hp : Continuous p) :
    Continuous (fun x => mk ρ (b x) (a x) (p x)) :=
  hb.prodMk (ha.prodMk hp)

lemma continuous_act (hcont : Continuous (fun p : P × F => ρ p.1 p.2)) :
    Continuous (fun x : P × Fˣ => act ρ x.1 x.2) := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  exact hcont.comp (continuous_fst.prodMk (Units.continuous_val.comp continuous_snd))

lemma topological [IsTopologicalGroup P] (hcont : Continuous (fun p : P × F => ρ p.1 p.2)) :
    IsTopologicalGroup (Aff ρ) where
  continuous_mul := by
    have cb := continuous_b ρ
    have ca := continuous_a ρ
    have cp := continuous_p ρ
    have cu := Units.continuous_val.comp ca
    exact continuous_mk ρ
      ((cb.comp continuous_fst).add ((cu.comp continuous_fst).mul
        (hcont.comp ((cp.comp continuous_fst).prodMk (cb.comp continuous_snd)))))
      ((ca.comp continuous_fst).mul ((continuous_act ρ hcont).comp
        ((cp.comp continuous_fst).prodMk (ca.comp continuous_snd))))
      ((cp.comp continuous_fst).mul (cp.comp continuous_snd))
  continuous_inv := by
    have cp := (continuous_p ρ).inv
    have ca := (continuous_act ρ hcont).comp (cp.prodMk (continuous_a ρ).inv)
    exact continuous_mk ρ ((Units.continuous_val.comp ca).neg.mul
      (hcont.comp (cp.prodMk (continuous_b ρ)))) ca cp

lemma local_solvability [T2Space P]
    (hfinite : ∀ s : Finset P, (Subgroup.closure (s : Set P) : Set P).Finite)
    (hsol : ∀ H : Subgroup P, (H : Set P).Finite → Group.IsSolvable H)
    (H : Subgroup (Aff ρ)) (s : Finset (Aff ρ))
    (hs : closure (Subgroup.closure (s : Set (Aff ρ)) : Set (Aff ρ)) = (H : Set (Aff ρ))) :
    Group.IsSolvable H := by
  classical
  let K := Subgroup.closure (s.image (proj ρ) : Set P)
  have hK : (K : Set P).Finite := hfinite _
  have hle : Subgroup.closure (s : Set (Aff ρ)) ≤ K.comap (proj ρ) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact Subgroup.subset_closure (Finset.mem_image_of_mem (proj ρ) hx)
  have hp : Continuous (proj ρ) := continuous_p ρ
  have hclosed : IsClosed (K.comap (proj ρ) : Set (Aff ρ)) := hK.isClosed.preimage hp
  apply solvable_of_image ρ H
  apply hsol
  apply hK.subset
  apply Subgroup.map_le_iff_le_comap.mpr
  change (H : Set (Aff ρ)) ⊆ (K.comap (proj ρ) : Set (Aff ρ))
  rw [← hs]
  exact closure_minimal hle hclosed

/-- A closed annulus bounded away from zero is compact in the unit group. -/
def annulus (c : Fˣ) : Set Fˣ := {u | 1 ≤ ‖(u : F)‖ ∧ ‖(u : F)‖ ≤ ‖(c : F)‖}

lemma compact_annulus [ProperSpace F] (c : Fˣ) : IsCompact (annulus c) := by
  let A : Set F := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ ‖(c : F)‖}
  have hA : IsCompact A := by
    apply (isCompact_closedBall (0 : F) ‖(c : F)‖).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2
  have hr : A ⊆ range (Units.val : Fˣ → F) := by
    intro x hx
    have h : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx.1
    exact ⟨Units.mk0 x (norm_pos_iff.mp h), rfl⟩
  exact Units.isEmbedding_val₀.isInducing.isCompact_preimage' hA hr

lemma scale_into_annulus (c : Fˣ) (hc : 1 < ‖(c : F)‖) (u : Fˣ) :
    ∃ n : ℤ, u / c ^ n ∈ annulus c := by
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr u.ne_zero) hc
  have hc0 := zero_lt_one.trans hc
  have hn0 : 0 < ‖(c : F)‖ ^ n := zpow_pos hc0 _
  rw [zpow_add_one₀ hc0.ne', mul_comm] at hn'
  refine ⟨n, ?_⟩
  change 1 ≤ ‖((u / c ^ n : Fˣ) : F)‖ ∧ ‖((u / c ^ n : Fˣ) : F)‖ ≤ ‖(c : F)‖
  rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
  exact ⟨(one_le_div hn0).mpr hn, (div_le_iff₀ hn0).mpr hn'.le⟩

/-- The annulus supplies every dilation. A single nonzero translation and
these dilations supply all translations. -/
lemma compact_generation [ProperSpace F] [CompactSpace P] :
    ∃ s : Set (Aff ρ), IsCompact s ∧ Subgroup.closure s = ⊤ := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm F
  let c := Units.mk0 x (norm_pos_iff.mp (zero_lt_one.trans hx))
  have hc : 1 < ‖(c : F)‖ := hx
  let s := (dil ρ '' annulus c ∪ range (aut ρ)) ∪ {tr ρ 1}
  refine ⟨s, ?_, ?_⟩
  · have cd : Continuous (dil ρ) :=
      continuous_mk ρ continuous_const continuous_id continuous_const
    have ca : Continuous (aut ρ) :=
      continuous_mk ρ continuous_const continuous_const continuous_id
    exact (((compact_annulus c).image cd).union (isCompact_range ca)).union isCompact_singleton
  let H := Subgroup.closure s
  have ha (u : Fˣ) (hu : u ∈ annulus c) : dil ρ u ∈ H :=
    Subgroup.subset_closure (show dil ρ u ∈ s from Or.inl (Or.inl ⟨u, hu, rfl⟩))
  have hd (u : Fˣ) : dil ρ u ∈ H := by
    obtain ⟨n, hn⟩ := scale_into_annulus c hc u
    have h := H.mul_mem (ha _ hn) (H.zpow_mem (ha c ⟨hc.le, le_rfl⟩) n)
    rwa [← map_zpow, ← map_mul, div_mul_cancel] at h
  have ht (y : F) : tr ρ y ∈ H := by
    by_cases hy : y = 0
    · subst y
      exact H.one_mem
    let u := Units.mk0 y hy
    have h1 : tr ρ 1 ∈ H := Subgroup.subset_closure (show tr ρ 1 ∈ s from Or.inr rfl)
    have h := H.mul_mem (hd u) h1
    rw [dil_tr, mul_one, H.mul_mem_cancel_right (hd u)] at h
    exact h
  have hp (q : P) : aut ρ q ∈ H :=
    Subgroup.subset_closure (show aut ρ q ∈ s from Or.inl (Or.inr ⟨q, rfl⟩))
  apply top_unique
  intro g _
  rw [decompose ρ g]
  exact H.mul_mem (H.mul_mem (ht _) (hd _)) (hp _)

end Aff

end Construction

/-- The semilinear affine group witnesses the negative answer. -/
theorem affine {F P : Type} [NontriviallyNormedField F] [ProperSpace F] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P]
    (hfinite : ∀ s : Finset P, (Subgroup.closure (s : Set P) : Set P).Finite)
    (hsol : ∀ H : Subgroup P, (H : Set P).Finite → Group.IsSolvable H)
    (hns : ¬ Group.IsSolvable P) (ρ : P →* (F ≃+* F)) (hinj : Function.Injective ρ)
    (hcont : Continuous (fun p : P × F => ρ p.1 p.2)) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ T2Space G ∧
      (∃ s : Set G, IsCompact s ∧ Subgroup.closure s = ⊤) ∧
      (∀ H : Subgroup G, IsClosed (H : Set G) →
        (∃ s : Finset G, closure (Subgroup.closure (s : Set G) : Set G) = (H : Set G)) →
        Group.IsSolvable H) ∧
      (∃ x : G, x ≠ 1 ∧
        ∀ (Q : Type v) [Group Q] [Group.IsSolvable Q] (f : G →* Q), f x = 1) := by
  refine ⟨Aff ρ, inferInstance, inferInstance, Aff.topological ρ hcont,
    inferInstance, inferInstance, Aff.compact_generation ρ, ?_,
    Aff.tr ρ 1, ?_, Aff.killed ρ hinj hns⟩
  · rintro H _ ⟨s, hs⟩
    exact Aff.local_solvability ρ hfinite hsol H s hs
  · intro heq
    exact one_ne_zero (congrArg Aff.b heq)

end K937

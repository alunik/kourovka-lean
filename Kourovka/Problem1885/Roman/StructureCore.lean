import Roman.Defs

/-! Groups with the abelian orbit property. -/

namespace Roman.GroupStep
open Subgroup
open scoped commutatorElement
universe u

/-- A soluble group version of the finite-index criterion, supplied separately. -/
def PI : Prop := ∀ {H : Type u} [Group H] [Group.FG H] [Group.IsSolvable H]
  (V : Subgroup H), (∀ g : H, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ V) → V.FiniteIndex

variable {G : Type u} [Group G]

lemma orbit_sub (o : OrbitLaw G) (P : Subgroup G) : OrbitLaw P := by
  intro a t h
  obtain ⟨n, hn, hc⟩ := o a t (fun i j => congrArg Subtype.val (h i j).eq)
  exact ⟨n, hn, Subtype.ext hc.eq⟩

lemma fg_sub {P : Subgroup G} (h : Noeth P) (S : Subgroup P) : S.FG := by
  have : Group.FG (S.map P.subtype) := h _ (Subgroup.map_subtype_le S)
  let e := (S.equivMapOfInjective P.subtype P.subtype_injective).symm
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

lemma ab_comm (A : Subgroup G) (ha : IsMulCommutative A)
    {x y : G} (hx : x ∈ A) (hy : y ∈ A) : Commute x y :=
  (le_centralizer_iff_isMulCommutative.mpr ha hy) x hx

lemma ab_map {P : Subgroup G} {D : Subgroup P} (hd : IsMulCommutative D) :
    IsMulCommutative (D.map P.subtype) := by
  apply le_centralizer_iff_isMulCommutative.mp
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact congrArg Subtype.val (ab_comm D hd hy hx).eq

/-- The normal core supplies a single exponent taking the whole group into an
abelian subgroup. The subgroup of powers is then characteristic. -/
lemma characteristic_va (pi : PI.{u}) [Group.FG G] [Group.IsSolvable G] (v : VA G) :
    ∃ D : Subgroup G, D.Characteristic ∧ D.FiniteIndex ∧ IsMulCommutative D := by
  obtain ⟨A,hi,ha⟩ := v
  let m := A.normalCore.index
  let D := Subgroup.closure (Set.range fun x : G => x ^ m)
  have hm : 0 < m := Subgroup.index_pos
  have hd (x : G) : x ^ m ∈ D := Subgroup.subset_closure ⟨x,rfl⟩
  have le : D ≤ A := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact A.normalCore_le (A.normalCore.pow_index_mem x)
  refine ⟨D, ?_, pi D (fun x => ⟨m,hm,hd x⟩), ?_⟩
  · apply Subgroup.characteristic_iff_le_comap.mpr
    intro e
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    change e (x ^ m) ∈ D
    rw [map_pow]
    exact hd _
  · apply le_centralizer_iff_isMulCommutative.mp
    exact fun _ hx _ hy => (ab_comm A ha (le hy) (le hx)).eq

/-- A finitely generated group of elements commuting with some power of a
fixed element (the power may depend on the element) has a common power. -/
lemma power_all {H : Type*} [Group H] (S : Subgroup G) (hs : S.FG)
    (f : G →* H) (t : H)
    (h : ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ Commute (t ^ n) (f x)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, Commute (t ^ n) (f x) := by
  classical
  obtain ⟨s,hs'⟩ := Subgroup.isMulFG_iff.mp hs
  have aux (r : Finset G) (hr : (r : Set G) ⊆ S) :
      ∃ n : ℕ, 0 < n ∧ ∀ x ∈ r, Commute (t ^ n) (f x) := by
    induction r using Finset.induction_on with
    | empty => exact ⟨1,by decide,by simp⟩
    | @insert a r ha ih =>
      obtain ⟨i,hi,ci⟩ := h a (hr (by simp))
      obtain ⟨j,hj,cj⟩ := ih (fun x hx => hr (by simp [hx]))
      refine ⟨i*j, Nat.mul_pos hi hj, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rw [pow_mul]
        exact ci.pow_left j
      · rw [Nat.mul_comm, pow_mul]
        exact (cj x hx).pow_left i
  have sub : (s : Set G) ⊆ S := by rw [← hs']; exact Subgroup.subset_closure
  obtain ⟨n,hn,cn⟩ := aux s sub
  have le : S ≤ (centralizer {t^n}).comap f := by
    rw [← hs']
    exact (Subgroup.closure_le _).mpr fun x hx =>
      Subgroup.mem_centralizer_singleton_iff.mpr (cn x hx).symm.eq
  exact ⟨n,hn,fun x hx => (Subgroup.mem_centralizer_singleton_iff.mp (le hx)).symm⟩

lemma ab_orbit (o : OrbitLaw G) (A : Subgroup G) [A.Normal] (ha : IsMulCommutative A)
    (x : G) (hx : x ∈ A) (t : G) : ∃ n : ℕ, 0 < n ∧ Commute (t ^ n) x :=
  o x t fun _ _ => ab_comm A ha (Subgroup.Normal.conj_mem _ hx _)
    (Subgroup.Normal.conj_mem _ hx _)

lemma pow_mod (P : Subgroup G) (D : Subgroup P) [D.Characteristic] [D.FiniteIndex]
    [P.Normal] (t x : G) (hx : ∀ i : ℕ, ⁅t ^ i, x⁆ ∈ P) :
    let f := QuotientGroup.mk' (D.map P.subtype)
    ∃ n : ℕ, 0 < n ∧ Commute (f t ^ n) (f x) := by
  let f := QuotientGroup.mk' (D.map P.subtype)
  let a : ℕ → P := fun i => ⟨⁅t ^ i, x⁆,hx i⟩
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => QuotientGroup.mk' D (a i))
  obtain ⟨i,j,hlt,he⟩ : ∃ i j, i < j ∧ QuotientGroup.mk' D (a i) =
      QuotientGroup.mk' D (a j) := by
    rcases hn.lt_or_gt with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  have e : f ⁅t ^ i, x⁆ = f ⁅t ^ j, x⁆ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact ⟨_,QuotientGroup.eq_iff_div_mem.mp he,rfl⟩
  rw [map_commutatorElement, map_commutatorElement, map_pow, map_pow,
    commutatorElement_def, commutatorElement_def, mul_right_cancel_iff,
    ← Nat.add_sub_of_le hlt.le, pow_add, mul_inv_rev] at e
  refine ⟨j-i,Nat.sub_pos_of_lt hlt,?_⟩
  change f t ^ (j-i) * f x = f x * f t ^ (j-i)
  have ee := congrArg (fun z => (f t ^ i)⁻¹ * z * f t ^ i) e
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at ee
  rw [← mul_assoc] at ee
  exact mul_inv_eq_iff_eq_mul.mp ee.symm

end Roman.GroupStep

namespace Roman.GroupStep
open Subgroup

universe u
variable {G : Type u} [Group G]

/-- If a power of t centralizes x modulo A, with x centralizing the abelian
group A, then all conjugates along that stride commute. -/
lemma lift_orbit (o : OrbitLaw G) {A : Subgroup G} [A.Normal]
    (ha : IsMulCommutative A) (x : G) (hx : x ∈ centralizer (A : Set G))
    (t : G) (h : Commute (QuotientGroup.mk' A t) (QuotientGroup.mk' A x)) :
    ∃ n : ℕ, 0 < n ∧ Commute (t^n) x := by
  let f := QuotientGroup.mk' A
  let z (i : ℤ) := t ^ i * x * (t ^ i)⁻¹
  have dz (i : ℤ) : z i * x⁻¹ ∈ A := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (z i * x⁻¹) = 1
    dsimp only [z]
    rw [map_mul, map_inv, map_mul, map_mul, map_zpow, map_inv, map_zpow,
        (h.zpow_left i).eq, mul_inv_cancel_right, mul_inv_cancel]
  apply o x t
  intro i j
  have hh (i : ℤ) : Commute (z i * x⁻¹) x := hx _ (dz i)
  have e := ((ab_comm A ha (dz i) (dz j)).mul_right (hh i)).mul_left
    ((hh j).symm.mul_right (Commute.refl x))
  simpa only [inv_mul_cancel_right] using e

lemma index_centralizer (pi : PI.{u}) [Group.IsSolvable G] [Group.FG G] (A : Subgroup G)
    (hfg : A.FG) (h : ∀ x ∈ A, ∀ t : G, ∃ n : ℕ, 0 < n ∧ Commute (t ^ n) x) :
    (centralizer (A : Set G)).FiniteIndex := by
  apply pi
  intro t
  obtain ⟨n, hn, hc⟩ := power_all A hfg (MonoidHom.id G) t (fun x hx => h x hx t)
  exact ⟨n, hn, fun x hx => (hc x hx).symm.eq⟩

/-- If the commutator subgroup is virtually abelian, so is the group. -/
lemma va_step (pi : PI.{u}) [Group.IsSolvable G] (o : OrbitLaw G)
    (hn : ∀ S : Subgroup G, S.FG) (hv : VA (_root_.commutator G)) : VA G := by
  let P := _root_.commutator G
  have : Group.FG G := Group.fg_def.mpr (hn ⊤)
  have : Group.FG P := hn P
  obtain ⟨D, hd, hi, ha⟩ := characteristic_va pi hv
  let A := D.map P.subtype
  have ab : IsMulCommutative A := ab_map ha
  let C := centralizer (A : Set G)
  have : C.FiniteIndex := index_centralizer pi A (hn A) (ab_orbit o A ab)
  have : (centralizer (C : Set G)).FiniteIndex := by
    apply index_centralizer pi C (hn C)
    intro x hx t
    obtain ⟨n,hn',hc⟩ := pow_mod P D t x (fun i =>
      Subgroup.commutator_mem_commutator (mem_top _) (mem_top _))
    rw [← map_pow] at hc
    obtain ⟨m,hm,cm⟩ := lift_orbit o ab x hx (t^n) hc
    exact ⟨n*m,Nat.mul_pos hn' hm,by rw [pow_mul]; exact cm⟩
  refine ⟨C ⊓ centralizer (C : Set G), inferInstance, ?_⟩
  exact le_centralizer_iff_isMulCommutative.mp (fun _ hx _ hy => hx.2 _ hy.1)

lemma derived_shift (G : Type u) [Group G] (n : ℕ) :
    (Subgroup.derivedSeries (_root_.commutator G) n).map (_root_.commutator G).subtype =
      Subgroup.derivedSeries G (n+1) := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.range_subtype, Subgroup.derivedSeries_one]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]
    rfl

lemma va_induction (pi : PI.{u}) [Group.IsSolvable G] (o : OrbitLaw G)
    (hn : ∀ S : Subgroup G, S.FG) (n : ℕ) (hd : Subgroup.derivedSeries G n = ⊥) : VA G := by
  induction n generalizing G with
  | zero =>
    refine ⟨⊤, inferInstance, ?_⟩
    rw [Subgroup.derivedSeries_zero] at hd
    rw [hd]
    infer_instance
  | succ n ih =>
    apply va_step pi o hn
    apply ih (orbit_sub o (_root_.commutator G)) (fg_sub (fun S _ => hn S))
    apply (Subgroup.map_subtype_inj (H := _root_.commutator G)).mp
    rw [derived_shift,hd,Subgroup.map_bot]

lemma va_aux (pi : PI.{u}) [Group.IsSolvable G] (o : OrbitLaw G) (P : Subgroup G)
    (hn : Noeth P) : VA P := by
  obtain ⟨n,hd⟩ := Group.IsSolvable.solvable (G := P)
  exact va_induction pi (orbit_sub o P) (fg_sub hn) n hd

end Roman.GroupStep

/-! Simultaneous control of conjugation on a normal Noetherian subgroup. -/

namespace Roman.GroupStep
open Subgroup
open scoped commutatorElement

universe u
variable {G : Type u} [Group G]

/-- The element fixes A pointwise and acts trivially on P modulo A. -/
def fixesLayers (P A : Subgroup G) [A.Normal] (g : G) : Prop :=
  (∀ d ∈ A, Commute g d) ∧
    (∀ x ∈ P, Commute (QuotientGroup.mk' A g) (QuotientGroup.mk' A x))

variable {P A : Subgroup G} [P.Normal] [A.Normal]

omit [P.Normal] in
lemma fixesLayers.pow {g : G} (h : fixesLayers P A g) (n : ℕ) :
    fixesLayers P A (g^n) := by
  refine ⟨fun d hd => (h.1 d hd).pow_left n, fun x hx => ?_⟩
  rw [map_pow]
  exact (h.2 x hx).pow_left n

lemma fixesLayers.conj {g : G} (h : fixesLayers P A g) (b : G) :
    fixesLayers P A (b * g * b⁻¹) := by
  let f := QuotientGroup.mk' A
  constructor
  · intro d hd
    have c := (h.1 _ (Subgroup.Normal.conj_mem d hd b⁻¹)).conj b
    simpa [mul_assoc] using c
  · intro x hx
    have c := (h.2 _ (Subgroup.Normal.conj_mem x hx b⁻¹)).conj (f b)
    simpa [f, map_mul, map_inv, mul_assoc] using c

omit [P.Normal] in
lemma fixesLayers.correction {g : G} (h : fixesLayers P A g) {x : G} (hx : x ∈ P) :
    ⁅g,x⁆ ∈ A := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' A ⁅g,x⁆ = 1
  rw [map_commutatorElement]
  exact (h.2 x hx).commutator_eq

omit [P.Normal] in
lemma fixesLayers.act_mul {g k : G} (hg : fixesLayers P A g) (hk : fixesLayers P A k)
    {x : G} (hx : x ∈ P) :
    g * k * x * (g * k)⁻¹ = ⁅k,x⁆ * ⁅g,x⁆ * x := by
  calc
    _ = g * ⁅k,x⁆ * x * g⁻¹ := by simp [commutatorElement_def, mul_assoc]
    _ = _ := by
      rw [(hg.1 _ (hk.correction hx)).eq]
      simp [commutatorElement_def, mul_assoc]

omit [P.Normal] in
lemma fixesLayers.comm (ha : IsMulCommutative A) {g k : G}
    (hg : fixesLayers P A g) (hk : fixesLayers P A k) {x : G} (hx : x ∈ P) :
    g * k * x * (g * k)⁻¹ = k * g * x * (k * g)⁻¹ := by
  rw [hg.act_mul hk hx, hk.act_mul hg hx, (ab_comm A ha (hk.correction hx) (hg.correction hx)).eq]

lemma fixes_pow (o : OrbitLaw G) (P : Subgroup G) [P.Normal] (hn : Noeth P)
    (D : Subgroup P) [D.Characteristic] [D.FiniteIndex] (ha : IsMulCommutative D) (t : G) :
    ∃ n : ℕ, 0 < n ∧ fixesLayers P (D.map P.subtype) (t ^ n) := by
  let A := D.map P.subtype
  let f := QuotientGroup.mk' A
  have hA : IsMulCommutative A := ab_map ha
  have hP (x : G) (hx : x ∈ P) (i : ℕ) : ⁅t ^ i, x⁆ ∈ P := by
    rw [commutatorElement_def]
    exact P.mul_mem (Subgroup.Normal.conj_mem x hx _) (P.inv_mem hx)
  obtain ⟨i,hi,ci⟩ := power_all A (hn _ (Subgroup.map_subtype_le D))
    (MonoidHom.id G) t (fun x hx => ab_orbit o A hA x hx t)
  obtain ⟨j,hj,cj⟩ := power_all P (hn _ le_rfl) f (f t)
    (fun x hx => pow_mod P D t x (hP x hx))
  refine ⟨i*j, Nat.mul_pos hi hj, ?_, ?_⟩
  · intro d hd
    rw [pow_mul]
    exact (ci d hd).pow_left j
  · intro x hx
    rw [map_pow, Nat.mul_comm, pow_mul]
    exact (cj x hx).pow_left i

lemma marker_identity {u b x : G} {n : ℕ} (ha : IsMulCommutative A)
    (ht : fixesLayers P A (u ^ n)) (hx : x ∈ P) :
    let l := b * u^n * b⁻¹ * u^(2*n) * b * (u^(3*n))⁻¹
    let j := u^(2*n) * b * (u^(2*n))⁻¹
    l * x * l⁻¹ = j * x * j⁻¹ := by
  let z := b * (u^(3*n))⁻¹
  let g := b * u^n * b⁻¹
  let k := u^(2*n)
  have hk : fixesLayers P A k := by
    dsimp only [k]
    rw [Nat.mul_comm,pow_mul]
    exact ht.pow 2
  have hg : fixesLayers P A g := ht.conj b
  have he := hg.comm ha hk (Subgroup.Normal.conj_mem x hx z)
  have e : k * g * z = u^(2*n) * b * (u^(2*n))⁻¹ := by
    dsimp only [z,k,g]
    rw [show 3*n = 2*n + n by omega, pow_add, mul_inv_rev]
    simp [mul_assoc]
  dsimp only
  rw [← e, show b * u ^ n * b⁻¹ * u ^ (2 * n) * b * (u ^ (3 * n))⁻¹ = g * k * z by
    dsimp only [g,k,z]; rw [mul_assoc (g * k)]]
  simpa only [mul_inv_rev,mul_assoc] using he

end Roman.GroupStep

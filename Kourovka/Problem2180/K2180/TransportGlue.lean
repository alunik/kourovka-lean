import K2180.TransportCuts
import K2180.Transport

/-! Assembly of closed-interval conjugators on a cofinal chain of
cuts. Both ends of each gap are included in the gluing formula. -/
namespace K2180.Transport
open Set
open K2179.Localized (Supported)
noncomputable section

abbrev Gap (a : ℤ → ℝ) (i : ℤ) := Icc (a i) (a (i+1))
abbrev OpenGap (a : ℤ → ℝ) (i : ℤ) := Ioo (a i) (a (i+1))

structure Chain (a : ℤ → ℝ) : Prop where
  strict : StrictMono a
  cover : ∀ x, ∃ i, x ∈ Gap a i

variable {a b t : ℤ → ℝ} {f g C : Line}

theorem Chain.of_bounds (h : StrictMono a) (lo : ∀ x, ∃ i, a i ≤ x)
    (hi : ∀ x, ∃ i, x ≤ a i) : Chain a := by
  refine ⟨h,?_⟩
  intro x
  obtain ⟨i,hi'⟩ := lo x
  obtain ⟨j,hj⟩ := hi x
  have hle : i ≤ j := h.le_iff_le.mp (hi'.trans hj)
  have hfin (n : ℕ) (e : x ≤ a (i + (n:ℤ))) : ∃ k, x ∈ Gap a k := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero] at e
      exact ⟨i,hi',e.trans (h.monotone (by omega))⟩
    | succ n ih =>
      by_cases k : x ≤ a (i + (n:ℤ))
      · exact ih k
      exact ⟨i + n,(not_le.mp k).le,by simpa only [Nat.cast_succ,add_assoc] using e⟩
  exact hfin (j-i).toNat (by rwa [show i + ((j-i).toNat:ℤ) = j by omega])

theorem Chain.step (h : Chain a) (i : ℤ) : a i < a (i+1) := h.strict (by omega)

theorem Chain.separate (h : Chain a) :
    Pairwise fun i j => Disjoint (OpenGap a i) (OpenGap a j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases ne.lt_or_gt with e|e
  · exact (h.strict.monotone (show i+1 ≤ j by omega)).not_gt (hy.1.trans hx.2)
  exact (h.strict.monotone (show j+1 ≤ i by omega)).not_gt (hx.1.trans hy.2)

structure Pieces (a b : ℤ → ℝ) where
  source : Chain a
  dest : Chain b
  localIso : ∀ i, Gap a i ≃o Gap b i

namespace Pieces
variable (P : Pieces a b)

theorem lower (i : ℤ) (x : Gap a i) (hx : (x:ℝ) = a i) :
    (P.localIso i x : ℝ) = b i := by
  let y : Gap b i := ⟨b i,le_rfl,(P.dest.step i).le⟩
  obtain ⟨z,hz⟩ := (P.localIso i).surjective y
  have h : x ≤ z := hx.le.trans z.property.1
  have e := (P.localIso i).monotone h
  rw [hz] at e
  exact le_antisymm e (P.localIso i x).property.1

theorem upper (i : ℤ) (x : Gap a i) (hx : (x:ℝ) = a (i+1)) :
    (P.localIso i x : ℝ) = b (i+1) := by
  let y : Gap b i := ⟨b (i+1),(P.dest.step i).le,le_rfl⟩
  obtain ⟨z,hz⟩ := (P.localIso i).surjective y
  have h : z ≤ x := z.property.2.trans hx.symm.le
  have e := (P.localIso i).monotone h
  rw [hz] at e
  exact le_antisymm (P.localIso i x).property.2 e

theorem joint {i j : ℤ} {x : ℝ} (hx : x ∈ Gap a i) (hy : x ∈ Gap a j) (h : i < j) :
    (P.localIso i ⟨x,hx⟩ : ℝ) = (P.localIso j ⟨x,hy⟩ : ℝ) := by
  have he := P.source.strict.monotone (show i+1 ≤ j by omega)
  have hi : x = a (i+1) := le_antisymm hx.2 (he.trans hy.1)
  have hj : x = a j := le_antisymm (hx.2.trans he) hy.1
  rw [P.upper i ⟨x,hx⟩ hi,P.lower j ⟨x,hy⟩ hj,P.source.strict.injective (hi.symm.trans hj)]

theorem coherent {i j : ℤ} {x : ℝ} (hx : x ∈ Gap a i) (hy : x ∈ Gap a j) :
    (P.localIso i ⟨x,hx⟩ : ℝ) = (P.localIso j ⟨x,hy⟩ : ℝ) := by
  rcases lt_trichotomy i j with h|h|h
  · exact P.joint hx hy h
  · subst j; rfl
  exact (P.joint hy hx h).symm

def value (x : ℝ) : ℝ :=
  P.localIso (P.source.cover x).choose ⟨x,(P.source.cover x).choose_spec⟩

theorem on_gap {i : ℤ} {x : ℝ} (hx : x ∈ Gap a i) :
    P.value x = (P.localIso i ⟨x,hx⟩ : ℝ) :=
  P.coherent (P.source.cover x).choose_spec hx

theorem maps (i : ℤ) : MapsTo P.value (Gap a i) (Gap b i) := by
  intro x hx
  rw [P.on_gap hx]
  exact (P.localIso i ⟨x,hx⟩).property

theorem left (i : ℤ) : P.value (a i) = b i := by
  have h : a i ∈ Gap a i := ⟨le_rfl,(P.source.step i).le⟩
  rw [P.on_gap h]
  exact P.lower i _ rfl

theorem on_strict (i : ℤ) : StrictMonoOn P.value (Gap a i) := by
  intro x hx y hy h
  rw [P.on_gap hx,P.on_gap hy]
  exact (P.localIso i).strictMono (show (⟨x,hx⟩ : Gap a i) < ⟨y,hy⟩ from h)

end Pieces
namespace Pieces
variable (P : Pieces a b)

theorem inc : StrictMono P.value := by
  intro x y h
  obtain ⟨i,hx⟩ := P.source.cover x
  obtain ⟨j,hy⟩ := P.source.cover y
  rcases lt_trichotomy i j with e|e|e
  · have le := P.dest.strict.monotone (show i+1 ≤ j by omega)
    rcases hx.2.eq_or_lt with hx'|hx'
    · rcases hy.1.eq_or_lt with hy'|hy'
      · have ij : i+1 < j := P.source.strict.lt_iff_lt.mp (hx'.symm.trans_lt (h.trans_eq hy'.symm))
        rw [hx',← hy',P.left,P.left]
        exact P.dest.strict ij
      have hlt := P.on_strict j (show a j ∈ Gap a j from ⟨le_rfl,(P.source.step j).le⟩) hy hy'
      rw [P.left] at hlt
      exact ((P.maps i hx).2.trans le).trans_lt hlt
    have hlt := P.on_strict i hx (show a (i+1) ∈ Gap a i from ⟨(P.source.step i).le,le_rfl⟩) hx'
    rw [P.left] at hlt
    exact hlt.trans_le (le.trans (P.maps j hy).1)
  · subst j; exact P.on_strict i hx hy h
  exact (not_lt_of_ge (hy.2.trans ((P.source.strict.monotone (show j+1 ≤ i by omega)).trans hx.1)) h).elim

theorem onto : Function.Surjective P.value := by
  intro y
  obtain ⟨i,hy⟩ := P.dest.cover y
  obtain ⟨x,hx⟩ := (P.localIso i).surjective ⟨y,hy⟩
  exact ⟨x,(P.on_gap x.property).trans (congrArg Subtype.val hx)⟩

def glue : Line := StrictMono.orderIsoOfSurjective P.value P.inc P.onto

theorem glue_on (i : ℤ) (x : Gap a i) :
    P.glue x = (P.localIso i x : ℝ) := P.on_gap x.property

theorem cuts (i : ℤ) : P.glue (a i) = b i := P.left i

theorem conj (hp : ∀ i (x : Gap a i), ∃ y : Gap a i,
    f x = (y : ℝ) ∧ g (P.localIso i x) = (P.localIso i y : ℝ)) :
    P.glue * f * P.glue⁻¹ = g := by
  apply DFunLike.ext
  intro y
  obtain ⟨x,rfl⟩ := P.glue.surjective y
  change P.glue (f (P.glue.symm (P.glue x))) = g (P.glue x)
  rw [P.glue.symm_apply_apply]
  obtain ⟨i,hi⟩ := P.source.cover x
  obtain ⟨z,hz,he⟩ := hp i ⟨x,hi⟩
  change P.glue (f (⟨x,hi⟩ : Gap a i)) = g (P.glue (⟨x,hi⟩ : Gap a i))
  rw [hz,P.glue_on i z,P.glue_on i ⟨x,hi⟩,he]

end Pieces

theorem assemble (ha : Chain a) (hb : Chain b)
    (hp : ∀ i, GapMatch f g (a i) (a (i+1)) (b i) (b (i+1))) :
    ∃ C : Line, (∀ i, C (a i) = b i) ∧ C * f * C⁻¹ = g := by
  unfold GapMatch at hp
  choose F hF using hp
  let P : Pieces a b := ⟨ha,hb,F⟩
  exact ⟨P.glue,P.cuts,P.conj hF⟩

/-- Uniform displacement from an upper bound for the original tile
length and the two cut errors. -/
theorem displacement (ha : Chain a) (hC : ∀ i, C (a i) = b i) {M R : ℝ}
    (size : ∀ i, t (i+1) - t i ≤ M)
    (ea : ∀ i, |a i - t i| ≤ R) (eb : ∀ i, |b i - t i| ≤ R)
    (x : ℝ) : |C x - x| ≤ M + 2 * R := by
  obtain ⟨i,hx⟩ := ha.cover x
  have h₁ : b i ≤ C x := (hC i).symm.le.trans (C.monotone hx.1)
  have h₂ : C x ≤ b (i+1) := (C.monotone hx.2).trans (hC (i+1)).le
  exact abs_le.mpr ⟨by linarith [size i,hx.2,(abs_le.mp (ea (i+1))).2,(abs_le.mp (eb i)).1],
    by linarith [size i,hx.1,(abs_le.mp (ea i)).1,(abs_le.mp (eb (i+1))).2]⟩

#print axioms assemble
#print axioms displacement

/-! ## Interpolation at a cut and restriction to an open gap -/

abbrev Collar (t : ℤ → ℝ) (R : ℝ) (i : ℤ) := Icc (t i - 2*R) (t i + 2*R)

def AgreesNear (f g : Line) (x : ℝ) : Prop :=
  ∃ u v, u < x ∧ x < v ∧ EqOn f g (Icc u v)

theorem AgreesNear.at_point {x : ℝ} (h : AgreesNear f g x) : f x = g x := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  exact e ⟨hu.le,hv.le⟩

theorem interpolate_cut {l r x : ℝ} (hx : x ∈ Ioo l r) (hc : C x ∈ Ioo l r) :
    ∃ J : Line, Supported (Icc l r) J ∧
      ∃ u v, l < u ∧ v < r ∧ u < x ∧ x < v ∧ EqOn J C (Icc u v) := by
  have h₁ : C.symm l < x := C.lt_iff_lt.mp (by rw [C.apply_symm_apply]; exact hc.1)
  have h₂ : x < C.symm r := C.lt_iff_lt.mp (by rw [C.apply_symm_apply]; exact hc.2)
  obtain ⟨u,hlu,hux⟩ := exists_between (max_lt hx.1 h₁)
  obtain ⟨v,hxv,hvr⟩ := exists_between (lt_min hx.2 h₂)
  have left : l < C u := by
    have e := C.strictMono ((le_max_right _ _).trans_lt hlu)
    rwa [C.apply_symm_apply] at e
  have right : C v < r := by
    have e := C.strictMono (hvr.trans_le (min_le_right _ _))
    rwa [C.apply_symm_apply] at e
  have hl := (le_max_left _ _).trans_lt hlu
  have hr := hvr.trans_le (min_le_left _ _)
  obtain ⟨L,ll,lu⟩ := K2179.Barriers.two_points hl left
  obtain ⟨R,rv,rr⟩ := K2179.Barriers.two_points hr right
  obtain ⟨A,aL,aC⟩ := K2179.Barriers.splice lu
  obtain ⟨B,bA,bR⟩ := K2179.Barriers.splice ((aC v (hux.trans hxv).le).trans rv.symm)
  have lb : B l = l := by rw [bA _ (by linarith),aL _ hl.le,ll]
  have rb : B r = r := by rw [bR _ hr.le,rr]
  let tile : K2179.Barriers.Tile := ⟨l,r,(hx.1.trans hx.2).le⟩
  obtain ⟨J,hJ,hout⟩ := K2179.Barriers.fragment (f := B) (t := tile) lb rb
  refine ⟨J,hout,u,v,hl,hr,hux,hxv,?_⟩
  intro y hy
  exact (hJ y ⟨hl.le.trans hy.1,hy.2.trans hr.le⟩).trans
    ((bA _ hy.2).trans (aC _ hy.1))

theorem gap_piece (ha : Chain a) {F : Line} (hF : ∀ i, F (a i) = a i) (i : ℤ) :
    ∃ V : Line, Supported (OpenGap a i) V ∧ EqOn V F (Gap a i) := by
  let tile : K2179.Barriers.Tile := ⟨a i,a (i+1),(ha.step i).le⟩
  obtain ⟨V,hV,hout⟩ := K2179.Barriers.fragment (f := F) (t := tile) (hF i) (hF _)
  refine ⟨V,?_,fun x hx => hV x hx⟩
  intro x hx
  by_cases hy : x ∈ Gap a i
  · rw [hV _ hy]
    rcases hy.1.eq_or_lt with e|e
    · rw [← e,hF]
    rcases hy.2.eq_or_lt with h|h
    · rw [h,hF]
    exact (hx ⟨e,h⟩).elim
  exact hout _ hy

theorem paste_gaps (ha : Chain a) {F : Line} (hF : ∀ i, F (a i) = a i)
    {V : ℤ → Line} (hv : ∀ i, Supported (OpenGap a i) (V i))
    (he : ∀ i, EqOn (V i) F (Gap a i)) : paste ha.separate hv = F := by
  apply DFunLike.ext
  intro x
  by_cases hx : ∃ i, x ∈ OpenGap a i
  · obtain ⟨i,hi⟩ := hx
    exact (paste_on ha.separate hv i hi).trans (he i ⟨hi.1.le,hi.2.le⟩)
  rw [paste_off ha.separate hv hx]
  obtain ⟨i,hi⟩ := ha.cover x
  rcases hi.1.eq_or_lt with e|e
  · rw [← e,hF]
  rcases hi.2.eq_or_lt with h|h
  · rw [h,hF]
  exact (hx ⟨i,e,h⟩).elim

variable {R M : ℝ}

theorem collars_apart (ht : Chain t) (wide : ∀ i, 4*R < t (i+1) - t i) :
    Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases ne.lt_or_gt with e|e
  · linarith [hx.2,hy.1,wide i,ht.strict.monotone (show i+1 ≤ j by omega)]
  linarith [hx.1,hy.2,wide j,ht.strict.monotone (show j+1 ≤ i by omega)]

structure Layers (t a : ℤ → ℝ) (R : ℝ) (C : Line) where
  source : Chain a
  apart : Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j)
  wall : ℤ → Line
  core : ℤ → Line
  walls : ∀ i, Supported (Collar t R i) (wall i)
  cores : ∀ i, Supported (OpenGap a i) (core i)
  near : ∀ i, AgreesNear (paste apart walls) C (a i)
  factor : paste apart walls * paste source.separate cores = C

theorem fragment_with (ha : Chain a)
    (hd : Pairwise fun i j => Disjoint (Collar t R i) (Collar t R j))
    (J : ℤ → Line) (hs : ∀ i, Supported (Collar t R i) (J i))
    (hne : ∀ i, AgreesNear (paste hd hs) C (a i)) : Nonempty (Layers t a R C) := by
  let F : Line := (paste hd hs)⁻¹ * C
  have hF : ∀ i, F (a i) = a i := by
    intro i
    change (paste hd hs).symm (C (a i)) = a i
    rw [← (hne i).at_point,OrderIso.symm_apply_apply]
  choose V hv he using gap_piece ha hF
  refine ⟨⟨ha,hd,J,V,hs,hv,hne,?_⟩⟩
  rw [paste_gaps ha hF hv he]
  exact mul_inv_cancel_left _ _

theorem fragment (ha : Chain a) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (ea : ∀ i, |a i - t i| ≤ R) (eb : ∀ i, |C (a i) - t i| ≤ R) :
    Nonempty (Layers t a R C) := by
  have sub (i : ℤ) : a i ∈ Ioo (t i - 2*R) (t i + 2*R) :=
    ⟨by linarith [(abs_le.mp (ea i)).1],by linarith [(abs_le.mp (ea i)).2]⟩
  have sub' (i : ℤ) : C (a i) ∈ Ioo (t i - 2*R) (t i + 2*R) :=
    ⟨by linarith [(abs_le.mp (eb i)).1],by linarith [(abs_le.mp (eb i)).2]⟩
  choose J hs u v hlu hvr hux hxv he using fun i => interpolate_cut (sub i) (sub' i)
  have hd := collars_apart ht wide
  refine fragment_with ha hd J hs ?_
  intro i
  refine ⟨u i,v i,hux i,hxv i,?_⟩
  intro x hx
  have hx' : x ∈ Collar t R i := ⟨(hlu i).le.trans hx.1,hx.2.trans (hvr i).le⟩
  exact (paste_on hd hs i hx').trans (he i hx)

theorem bounded_layers (ha : Chain a) (hb : Chain b) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (size : ∀ i, t (i+1) - t i ≤ M)
    (ea : ∀ i, |a i - t i| ≤ R) (eb : ∀ i, |b i - t i| ≤ R)
    (hp : ∀ i, GapMatch f g (a i) (a (i+1)) (b i) (b (i+1))) :
    ∃ C : Line, (∀ i, C (a i) = b i) ∧ C * f * C⁻¹ = g ∧
      (∀ x, |C x - x| ≤ M + 2 * R) ∧ Nonempty (Layers t a R C) := by
  obtain ⟨C,hC,eq⟩ := assemble ha hb hp
  exact ⟨C,hC,eq,displacement ha hC size ea eb,
    fragment ha ht wide pos ea (fun i => by rw [hC]; exact eb i)⟩

#print axioms bounded_layers

/-! ## Assign each seam to exactly one adjacent tile -/

structure Strip where
  box : ℤ → Set ℝ
  disjoint : Pairwise fun i j => Disjoint (box i) (box j)
  entry : ℤ → Line
  supp : ∀ i, Supported (box i) (entry i)

namespace Strip

def total (S : Strip) : Line := paste S.disjoint S.supp

theorem on_box (S : Strip) {i : ℤ} {x : ℝ} (hx : x ∈ S.box i) :
    S.total x = S.entry i x := paste_on S.disjoint S.supp i hx

theorem off (S : Strip) {x : ℝ} (hx : ¬∃ i, x ∈ S.box i) : S.total x = x :=
  paste_off S.disjoint S.supp hx

theorem keeps (S : Strip) {i : ℤ} {x : ℝ} (hx : x ∈ S.box i) : S.total x ∈ S.box i := by
  rw [S.on_box hx]
  exact (S.supp i).maps hx

def restrict {ι : Type} (S : Strip) (e : ι ↪ ℤ) : Line :=
  paste (D := fun p => S.box (e p)) (fun _ _ ne => S.disjoint (e.injective.ne ne))
    (fun p => S.supp (e p))

theorem restrict_on {ι : Type} (S : Strip) (e : ι ↪ ℤ) {p : ι} {x : ℝ}
    (hx : x ∈ S.box (e p)) : S.restrict e x = S.entry (e p) x :=
  paste_on (D := fun q => S.box (e q)) (fun _ _ ne => S.disjoint (e.injective.ne ne))
    (fun q => S.supp (e q)) p hx

theorem restrict_off {ι : Type} (S : Strip) (e : ι ↪ ℤ) {x : ℝ}
    (hx : ¬∃ p, x ∈ S.box (e p)) : S.restrict e x = x :=
  paste_off (D := fun q => S.box (e q)) (fun _ _ ne => S.disjoint (e.injective.ne ne))
    (fun q => S.supp (e q)) hx

end Strip

abbrev Envelope (t : ℤ → ℝ) (R : ℝ) (i : ℤ) : Set ℝ :=
  Icc (t i - 3*R) (t (i+1) + 3*R)

namespace Layers
variable (L : Layers t a R C)

def nearLeft (tag : ℤ → Bool) : Strip where
  box := Collar t R
  disjoint := L.apart
  entry i := if tag i then L.wall i else 1
  supp i := by split <;> first | exact L.walls i | exact K2179.Localized.Supported.one _

def nearRight (tag : ℤ → Bool) : Strip where
  box i := Collar t R (i+1)
  disjoint := fun i j ne => L.apart (show i+1 ≠ j+1 by omega)
  entry i := if tag (i+1) then 1 else L.wall (i+1)
  supp i := by split <;> first | exact L.walls (i+1) | exact K2179.Localized.Supported.one _

def middle : Strip := ⟨OpenGap a,L.source.separate,L.core,L.cores⟩

end Layers

namespace Layers
variable (L : Layers t a R C)

theorem walls_eq (tag : ℤ → Bool) :
    (L.nearLeft tag).total * (L.nearRight tag).total = paste L.apart L.walls := by
  apply DFunLike.ext
  intro x
  change (L.nearLeft tag).total ((L.nearRight tag).total x) = _
  by_cases hx : ∃ i, x ∈ Collar t R i
  · obtain ⟨i,hi⟩ := hx
    have back : x ∈ (L.nearRight tag).box (i-1) := by
      change x ∈ Collar t R (i-1+1)
      simpa only [sub_add_cancel] using hi
    have front : (L.nearRight tag).total x ∈ (L.nearLeft tag).box i := by
      have e := (L.nearRight tag).keeps back
      change (L.nearRight tag).total x ∈ Collar t R (i-1+1) at e
      rwa [sub_add_cancel] at e
    rw [(L.nearLeft tag).on_box front,(L.nearRight tag).on_box back,paste_on L.apart L.walls i hi]
    cases ht : tag i <;> simp [nearLeft,nearRight,ht]
  have miss : ¬∃ j, x ∈ (L.nearRight tag).box j := fun ⟨j,hj⟩ => hx ⟨j+1,hj⟩
  rw [(L.nearRight tag).off miss,(L.nearLeft tag).off hx,paste_off L.apart L.walls hx]

theorem product_eq (tag : ℤ → Bool) :
    (L.nearLeft tag).total * (L.nearRight tag).total * L.middle.total = C := by
  rw [L.walls_eq tag]
  exact L.factor

def strips (tag : ℤ → Bool) : Fin 3 → Strip := ![L.nearLeft tag,L.nearRight tag,L.middle]

theorem exact_product (tag : ℤ → Bool) :
    (L.strips tag 0).total * (L.strips tag 1).total * (L.strips tag 2).total = C :=
  L.product_eq tag

theorem fits (tag : ℤ → Bool) (ht : Chain t) (pos : 0 < R)
    (ea : ∀ i, |a i - t i| ≤ R) (j : Fin 3) (i : ℤ) :
    (L.strips tag j).box i ⊆ Envelope t R i := by
  intro x hx
  have ht' := ht.step i
  fin_cases j
  · change x ∈ Collar t R i at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · change x ∈ Collar t R (i+1) at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · change x ∈ OpenGap a i at hx
    exact ⟨by linarith [hx.1,(abs_le.mp (ea i)).1],
      by linarith [hx.2,(abs_le.mp (ea (i+1))).2]⟩

end Layers

#print axioms Layers.exact_product
#print axioms Layers.fits

end
end K2180.Transport

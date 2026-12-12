import K2180.TransportGeometry
import K2180.TransportOriented

/-! The version with two guard cuts per marker. A marker owns its
seam and any assigned neighboring interior pieces. -/
namespace K2180.Transport
open Set
open K2179.Localized (Supported Site)
noncomputable section

variable {a b t : ℤ → ℝ} {C f g : Line} {R M : ℝ}

theorem GuardBand.chain (h : GuardBand t R a) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R) :
    Chain a := by
  apply Chain.of_bounds
  · apply strictMono_int_of_lt_succ
    intro n
    obtain ⟨i,hi⟩ : ∃ i : ℤ, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
    rcases hi with e|e
    · rw [e]; exact (h.inner i).1.trans (h.inner i).2
    rw [e,show 2*i+1+1=2*(i+1) by omega]
    linarith [h.right i,h.left (i+1),wide i]
  · intro x
    obtain ⟨i,hi⟩ := ht.cover x
    exact ⟨2*i,(h.inner i).1.le.trans hi.1⟩
  intro x
  obtain ⟨i,hi⟩ := ht.cover x
  exact ⟨2*(i+1)+1,hi.2.trans (h.inner (i+1)).2.le⟩

theorem GuardBand.bound (ha : GuardBand t R a) (hb : GuardBand t R b) (ht : Chain t)
    (size : ∀ i, t (i+1) - t i ≤ M) (hc : ∀ i, C (a i) = b i) (x : ℝ) :
    |C x - x| ≤ M + R := by
  obtain ⟨i,hi⟩ := ht.cover x
  have l := C.strictMono ((ha.inner i).1.trans_le hi.1)
  have r := C.strictMono (hi.2.trans_lt (ha.inner (i+1)).2)
  rw [hc] at l r
  exact abs_le.mpr ⟨by linarith [hb.left i,hi.2,size i],
    by linarith [hb.right (i+1),hi.1,size i]⟩


theorem interpolate_band {l r u v : ℝ} (h : u < v)
    (hl : l < u) (hr : v < r) (left : l < C u) (right : C v < r) :
    ∃ J : Line, Supported (Icc l r) J ∧ EqOn J C (Icc u v) := by
  obtain ⟨L,ll,lu⟩ := K2179.Barriers.two_points hl left
  obtain ⟨R,rv,rr⟩ := K2179.Barriers.two_points hr right
  obtain ⟨A,aL,aC⟩ := K2179.Barriers.splice lu
  obtain ⟨B,bA,bR⟩ := K2179.Barriers.splice ((aC v h.le).trans rv.symm)
  have lb : B l = l := by rw [bA _ (hl.trans h).le,aL _ hl.le,ll]
  have rb : B r = r := by rw [bR _ hr.le,rr]
  let tile : K2179.Barriers.Tile := ⟨l,r,(hl.trans (h.trans hr)).le⟩
  obtain ⟨J,hJ,hout⟩ := K2179.Barriers.fragment (f := B) (t := tile) lb rb
  refine ⟨J,hout,?_⟩
  intro y hy
  exact (hJ y ⟨hl.le.trans hy.1,hy.2.trans hr.le⟩).trans
    ((bA _ hy.2).trans (aC _ hy.1))

def BetweenGuards (a : ℤ → ℝ) (i : ℤ) := Icc (a (2*i+1)) (a (2*(i+1)))

structure Guarded (t a : ℤ → ℝ) (R : ℝ) (C : Line) extends Layers t t R C where
  band : GuardBand t R a
  agree : ∀ i, EqOn (paste apart walls) C (Gap a (2*i))


theorem GuardBand.inside (ha : GuardBand t R a) (pos : 0 < R) (i : ℤ) :
    Gap a (2*i) ⊆ Collar t R i := by
  intro x hx
  exact ⟨by linarith [ha.left i,hx.1],by linarith [ha.right i,hx.2]⟩

theorem GuardBand.interpolation (ha : GuardBand t R a) (hb : GuardBand t R b)
    (pos : 0 < R) (hc : ∀ i, C (a i) = b i) (i : ℤ) :
    ∃ J : Line, Supported (Collar t R i) J ∧ EqOn J C (Gap a (2*i)) := by
  apply interpolate_band ((ha.inner i).1.trans (ha.inner i).2)
  · linarith [ha.left i]
  · linarith [ha.right i]
  · rw [hc]
    linarith [hb.left i]
  · rw [hc]
    linarith [hb.right i]


theorem with_walls (ha : GuardBand t R a) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (J : ℤ → Line) (hs : ∀ i, Supported (Collar t R i) (J i))
    (he : ∀ i, EqOn (J i) C (Gap a (2*i))) :
    ∃ L : Guarded t a R C, L.wall = J := by
  let hd := collars_apart ht wide
  have ag (i : ℤ) : EqOn (paste hd hs) C (Gap a (2*i)) := by
    intro x hx
    exact (paste_on hd hs i (ha.inside pos i hx)).trans (he i hx)
  have near (i : ℤ) : AgreesNear (paste hd hs) C (t i) :=
    ⟨_,_,(ha.inner i).1,(ha.inner i).2,ag i⟩
  let H := (paste hd hs)⁻¹ * C
  have fixed (i : ℤ) : H (t i) = t i := by
    change (paste hd hs).symm (C (t i)) = t i
    rw [← (near i).at_point,OrderIso.symm_apply_apply]
  choose V hv eq using gap_piece ht fixed
  refine ⟨⟨⟨ht,hd,J,V,hs,hv,near,?_⟩,ha,ag⟩,rfl⟩
  rw [paste_gaps ht fixed hv eq]
  exact mul_inv_cancel_left _ _

theorem guarded (ha : GuardBand t R a) (hb : GuardBand t R b) (ht : Chain t)
    (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (hc : ∀ i, C (a i) = b i) : Nonempty (Guarded t a R C) := by
  choose J hs he using ha.interpolation hb pos hc
  exact (with_walls ha ht wide pos J hs he).nonempty


namespace Guarded
variable (L : Guarded t a R C)

def J : Line := paste L.apart L.walls

theorem core_formula (i : ℤ) {x : ℝ} (hx : x ∈ OpenGap t i) :
    L.core i x = L.J.symm (C x) := by
  apply L.J.injective
  rw [L.J.apply_symm_apply]
  have e := DFunLike.congr_fun L.factor x
  change L.J (paste L.source.separate L.cores x) = C x at e
  rw [paste_on L.source.separate L.cores i hx] at e
  exact e

theorem fixed (i : ℤ) {x : ℝ} (hx : x ∈ Gap a (2*i)) : L.J.symm (C x) = x := by
  have h : L.J x = C x := L.agree i hx
  rw [← h,L.J.symm_apply_apply]

include L in
theorem interior (i : ℤ) : BetweenGuards a i ⊆ OpenGap t i := by
  intro x hx
  exact ⟨(L.band.inner i).2.trans_le hx.1,hx.2.trans_lt (L.band.inner (i+1)).1⟩

theorem compact (i : ℤ) : Supported (BetweenGuards a i) (L.core i) := by
  intro x hx
  by_cases e : x ∈ OpenGap t i
  · rw [L.core_formula i e]
    by_cases h : x ≤ a (2*i+1)
    · exact L.fixed i ⟨((L.band.inner i).1.trans e.1).le,h⟩
    have h' : a (2*(i+1)) ≤ x := (not_le.mp (fun hn => hx ⟨(not_le.mp h).le,hn⟩)).le
    exact L.fixed (i+1) ⟨h',(e.2.trans (L.band.inner (i+1)).2).le⟩
  exact L.cores i x e

end Guarded

#print axioms Guarded.compact


namespace Ends
open Seam (owner atEnd entry distinct allocated)

def domain (B : ℤ → Set ℝ) (dir tag : ℤ → Bool) (slot : Bool) (j : ℤ) : Set ℝ :=
  {x | owner tag (atEnd dir slot j) = j ∧ x ∈ B (atEnd dir slot j)}

theorem disjoint {B : ℤ → Set ℝ} (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (dir tag : ℤ → Bool) (slot : Bool) :
    Pairwise fun i j => Disjoint (domain B dir tag slot i) (domain B dir tag slot j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨hi,hx⟩ ⟨hj,hy⟩
  have e : atEnd dir slot i ≠ atEnd dir slot j := by
    intro h
    exact ne (hi.symm.trans ((congrArg (owner tag) h).trans hj))
  exact Set.disjoint_left.mp (hd e) hx hy

def strip (S : Strip) (dir tag : ℤ → Bool) (slot : Bool) : Strip where
  box := domain S.box dir tag slot
  disjoint := disjoint S.disjoint dir tag slot
  entry := entry S.entry dir tag slot
  supp j := by
    intro x hx
    unfold entry
    split
    · rename_i he
      exact S.supp _ x (fun h => hx ⟨he,h⟩)
    · rfl

theorem enabled (S : Strip) (dir tag : ℤ → Bool)
    {i : ℤ} {slot : Bool} (hi : atEnd dir slot (owner tag i) = i)
    {x : ℝ} (hx : x ∈ S.box i) :
    (strip S dir tag slot).total x = S.entry i x := by
  have hm : x ∈ (strip S dir tag slot).box (owner tag i) := by
    change x ∈ domain S.box dir tag slot (owner tag i)
    exact ⟨congrArg (owner tag) hi,by rw [hi]; exact hx⟩
  rw [Strip.on_box _ hm]
  change entry S.entry dir tag slot (owner tag i) x = _
  simp [entry,hi]

theorem disabled (S : Strip) (dir tag : ℤ → Bool)
    {i : ℤ} {slot : Bool} (hi : atEnd dir slot (owner tag i) ≠ i)
    {x : ℝ} (hx : x ∈ S.box i) :
    (strip S dir tag slot).total x = x := by
  apply Strip.off
  rintro ⟨j,hj,hy⟩
  have eq : atEnd dir slot j = i := by
    by_contra ne
    exact Set.disjoint_left.mp (S.disjoint ne) hy hx
  exact hi (by rw [(congrArg (owner tag) eq).symm.trans hj,eq])

theorem split_eq (S : Strip) (dir tag : ℤ → Bool) :
    (strip S dir tag true).total * (strip S dir tag false).total = paste S.disjoint S.supp := by
  apply DFunLike.ext
  intro x
  change (strip S dir tag true).total ((strip S dir tag false).total x) = _
  by_cases hx : ∃ i, x ∈ S.box i
  · obtain ⟨i,hi⟩ := hx
    rw [paste_on S.disjoint S.supp i hi]
    rcases allocated dir tag i with h|h
    · have other : atEnd dir false (owner tag i) ≠ i :=
        fun e => distinct dir _ (h.trans e.symm)
      rw [disabled S dir tag other hi,enabled S dir tag h hi]
    have other : atEnd dir true (owner tag i) ≠ i :=
      fun e => distinct dir _ (e.trans h.symm)
    rw [enabled S dir tag h hi,disabled S dir tag other ((S.supp i).maps hi)]
  have off (slot : Bool) : ¬∃ j, x ∈ (strip S dir tag slot).box j :=
    fun ⟨_,hj⟩ => hx ⟨_,hj.2⟩
  rw [Strip.off _ (off false),Strip.off _ (off true),paste_off S.disjoint S.supp hx]

end Ends


namespace Guarded

variable (L : Guarded t a R C)

/-- Interiors are indexed here by their right endpoints. -/
def interiors : Strip where
  box i := OpenGap t (i-1)
  entry i := L.core (i-1)
  disjoint := fun _ _ ne => L.source.separate (by omega)
  supp i := L.cores (i-1)

def seams : Strip := ⟨Collar t R,L.apart,L.wall,L.walls⟩

theorem interiors_total : L.interiors.total = paste L.source.separate L.cores := by
  apply DFunLike.ext
  intro x
  by_cases h : ∃ i, x ∈ OpenGap t i
  · obtain ⟨i,hi⟩ := h
    have he : x ∈ L.interiors.box (i+1) := by
      change x ∈ OpenGap t (i+1-1)
      rwa [show i+1-1=i by omega]
    rw [Strip.on_box _ he,paste_on L.source.separate L.cores i hi]
    change L.core (i+1-1) x = _
    rw [show i+1-1=i by omega]
  rw [Strip.off _ (show ¬∃ i, x ∈ L.interiors.box i from fun ⟨i,hi⟩ => h ⟨i-1,hi⟩),
    paste_off L.source.separate L.cores h]

def slots (dir tag : ℤ → Bool) : Fin 3 → Strip :=
  ![L.seams, Ends.strip L.interiors dir tag true, Ends.strip L.interiors dir tag false]

theorem slots_product (dir tag : ℤ → Bool) :
    (L.slots dir tag 0).total * (L.slots dir tag 1).total * (L.slots dir tag 2).total = C := by
  change L.seams.total * (Ends.strip L.interiors dir tag true).total *
    (Ends.strip L.interiors dir tag false).total = C
  rw [mul_assoc,Ends.split_eq]
  change L.seams.total * L.interiors.total = C
  rw [L.interiors_total]
  exact L.factor

end Guarded

#print axioms Guarded.slots_product


namespace Guarded
variable (L : Guarded t a R C)

theorem end_fits (dir tag : ℤ → Bool) (slot : Bool) (i : ℤ) :
    (Ends.strip L.interiors dir tag slot).box i ⊆ Nearby t i := by
  intro x hx
  have e : x ∈ OpenGap t (Seam.atEnd dir slot i - 1) := hx.2
  unfold Seam.atEnd at e
  split at e
  · have r := e.2
    rw [sub_add_cancel] at r
    exact ⟨e.1.le,(r.trans (L.source.step i)).le⟩
  rw [show i+1-1=i by omega] at e
  exact ⟨((L.source.strict (show i-1 < i by omega)).trans e.1).le,e.2.le⟩

theorem fits (dir tag : ℤ → Bool) (wide : ∀ i, 4*R < t (i+1) - t i)
    (pos : 0 < R) (j : Fin 3) (i : ℤ) :
    (L.slots dir tag j).box i ⊆ Nearby t i := by
  fin_cases j
  · intro x hx
    change x ∈ Collar t R i at hx
    have h := wide (i-1)
    rw [sub_add_cancel] at h
    exact ⟨by linarith [hx.1],by linarith [hx.2,wide i]⟩
  · exact L.end_fits dir tag true i
  · exact L.end_fits dir tag false i

end Guarded


namespace Assignment

variable {τ : Type} {T : τ → Set Site} {π : ℝ → ℝ} {B : τ → Box}
variable (Q : Assignment T)

def outputs (L : Guarded t a R C) (dir tag : ℤ → Bool) (j : τ) (i : Fin 3) : Line :=
  (L.slots dir tag i).restrict (Q.number j)

theorem read_guarded {d : ℕ} (L : Guarded t a R C) (dir tag : ℤ → Bool)
    (u : History.Tuple d) (w : τ → Fin 3 → Word d)
    (hw : ∀ j i, eval u (w j i) = Q.outputs L dir tag j i) :
    eval u (Q.join w) = C := by
  have read (i : Fin 3) : eval u (Q.phase w i) = (L.slots dir tag i).total :=
    Q.combine_total _ u _ (fun j => hw j i)
  rw [join,History.append,History.append,read,read,read]
  exact L.slots_product dir tag

theorem guarded_requests (encl : Q.Neighbors π B t) (L : Guarded t a R C)
    (dir tag : ℤ → Bool) (wide : ∀ i, 4*R < t (i+1) - t i) (pos : 0 < R)
    (j : τ) (i : Fin 3) : Supported (target π (T j) (B j)) (Q.outputs L dir tag j i) := by
  apply supported_mono (Q.support _ _)
  rintro x ⟨p,hp⟩
  obtain ⟨z,hz,e⟩ := encl j p (L.fits dir tag wide pos i _ hp)
  exact ⟨p,p.property,z,hz,e⟩

end Assignment

#print axioms Assignment.read_guarded
#print axioms Assignment.guarded_requests

end
end K2180.Transport

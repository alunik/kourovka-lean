import K2179.Spacing
import K2179.Equivariant
import K2179.LocalRules

/-!
# Finite parent types and the two oriented boundaries

Each occurring type has a fixed length and a fixed child plan. Its charts
begin at the initial cut in the orientation read at the midpoint. The same
window also determines the signs and neighborhoods of both cuts and both
child midpoints. Each cut belongs to exactly one parent by its own sign.
-/

namespace K2179.Spacing.Selection

open K2179.Recurrence K2179.Selectors K2179.LocalRules K2179.Localized
open K2179.Stages (frame)

noncomputable section
variable {P : ℤ → Prop} {D z : ℝ} {k : ℕ}
variable (L : Selection P D)

theorem radius_pos (j : L.ParentId) : 0 < L.radius j := by
  have h := (L.next j).2.2.1
  unfold start stop at h
  omega

theorem offset_bound (i : L.Index) : (L.offset i).natAbs ≤ (L.radius i.1).natAbs := by
  have h := L.margins i
  have h₁ := L.width_pos i
  have h₂ := L.guard_pos
  unfold lo hi centre start stop occ Occ.atOffset at h
  split at h <;> dsimp at h <;> omega

/-- A face is initial for false and terminal for true, in parent orientation. -/
def faceOffset (j : L.ParentId) (b : Bool) : ℤ :=
  if b then L.radius j else -L.radius j

def face (j : L.ParentId) (b : Bool) : L.Cut :=
  ⟨(L.occ j).atOffset (L.faceOffset j b), by
    have hs := (L.next j).1
    have ht := (L.next j).2.1
    cases b <;> cases h : ternary j.val <;>
      simp [occ, Occ.atOffset, faceOffset, h, ← sub_eq_add_neg] <;> assumption⟩

theorem face_val (j : L.ParentId) (b : Bool) :
    (L.face j b).val = if b = ternary j.val then L.stop j else L.start j := by
  cases b <;> cases h : ternary j.val <;>
    simp [face, occ, Occ.atOffset, faceOffset, h, start, stop, sub_eq_add_neg]

theorem face_ne (j : L.ParentId) : L.face j false ≠ L.face j true := by
  intro h
  have e := congrArg Subtype.val h
  have hn := (L.next j).2.2.1
  rw [face_val, face_val] at e
  cases he : ternary j.val <;> simp [he] at e <;> omega

/-- The physical right neighbor owns a positive cut and the physical left
neighbor owns a negative cut. In the parent frame this is a signed test. -/
def owns (j : L.ParentId) (b : Bool) : Prop :=
  sign ternary (L.occ j) (L.faceOffset j b) = !b

theorem owns_physical (j : L.ParentId) (b : Bool) :
    L.owns j b ↔ (if ternary (L.face j b).val then L.start j else L.stop j) =
      (L.face j b).val := by
  have hh := (L.next j).2.2.1.ne
  have he : sign ternary (L.occ j) (L.faceOffset j b) =
      if ternary j.val then ternary (L.face j b).val else !(ternary (L.face j b).val) := by
    cases h : ternary j.val <;> simp [sign, face, occ, Occ.atOffset, h]
  rw [owns, he, face_val]
  cases b <;> cases h : ternary j.val <;> simp [hh, hh.symm]

theorem owns_sign {j : L.ParentId} {b : Bool} (h : L.owns j b) :
    ternary (L.face j b).val = if b then !(ternary j.val) else ternary j.val := by
  have hh : sign ternary (L.occ j) (L.faceOffset j b) = true ↔
      ternary (L.face j b).val = ternary j.val := sign_agrees ..
  unfold owns at h
  rw [h] at hh
  cases b <;> cases he : ternary j.val <;> simpa [he] using hh

abbrev Owned := {i : L.Index // L.owns i.1 i.2}

def ownedCut (i : L.Owned) : L.Cut := L.face i.val.1 i.val.2

theorem owner_side (i : L.Owned) :
    (if ternary (L.ownedCut i).val then L.start i.val.1 else L.stop i.val.1) =
      (L.ownedCut i).val :=
  (L.owns_physical _ _).mp i.property

theorem ownedCut_injective : Function.Injective L.ownedCut := by
  intro i j e
  have hi := L.owner_side i
  have hj := L.owner_side j
  rw [e] at hi
  have eq : i.val.1 = j.val.1 := by
    have h := next_cases (L.next i.val.1) (L.next j.val.1)
    have a := (L.next i.val.1).2.2.1
    have b := (L.next j.val.1).2.2.1
    apply Subtype.ext
    unfold start stop at *
    split at hi <;> rename_i hh <;> simp [hh] at hj <;> omega
  apply Subtype.ext
  refine Prod.ext eq ?_
  unfold ownedCut at e
  rw [eq] at e
  cases a : i.val.2 <;> cases b : j.val.2 <;> try rfl
  · rw [a,b] at e
    exact (L.face_ne _ e).elim
  · rw [a,b] at e
    exact (L.face_ne _ e.symm).elim

theorem ownedCut_surjective : Function.Surjective L.ownedCut := by
  intro c
  have ex : ∃ j : L.ParentId, ∃ b : Bool,
      L.face j b = c ∧ (if ternary c.val then L.start j else L.stop j) = c.val := by
    cases hc : ternary c.val
    · obtain ⟨x,hx⟩ := L.cuts.frequent.has_prev c.property
      obtain ⟨j,_,e⟩ := L.parent_of_next hx
      exact ⟨j,ternary j.val,Subtype.ext (by simp [face_val, e]),e⟩
    · obtain ⟨x,hx⟩ := L.cuts.frequent.has_next c.property
      obtain ⟨j,e,_⟩ := L.parent_of_next hx
      exact ⟨j,!(ternary j.val),Subtype.ext (by simp [face_val, e]),e⟩
  obtain ⟨j,b,e,h⟩ := ex
  exact ⟨⟨(j,b), (L.owns_physical j b).mpr (by rw [e]; exact h)⟩,e⟩

def ownedEquiv : L.Owned ≃ L.Cut :=
  Equiv.ofBijective L.ownedCut ⟨L.ownedCut_injective,L.ownedCut_surjective⟩

@[simp] theorem ownedEquiv_apply (i : L.Owned) :
    L.ownedEquiv i = L.face i.val.1 i.val.2 := rfl


/-- Integer chart origin at the initial face in parent coordinates. -/
def anchor (j : L.ParentId) : Site := ((L.face j false).val / 2, ternary j.val)

theorem doubled_anchor (j : L.ParentId) :
    doubled (L.anchor j) = (L.occ j).slide (-(L.radius j)) := by
  have h := L.cuts.even _ (L.face j false).property
  change Occ.mk (2 * ((L.face j false).val / 2)) (ternary j.val) =
    Occ.mk (L.face j false).val (ternary j.val)
  rw [show 2 * ((L.face j false).val / 2) = (L.face j false).val by omega]

theorem slide_twice (p : Occ) (d : ℤ) : (p.slide d).slide (-d) = p := by
  rcases p with ⟨x,b⟩
  cases b <;> simp [Occ.slide, Occ.atOffset]

theorem slide_anchor (j : L.ParentId) :
    (doubled (L.anchor j)).slide (L.radius j) = L.occ j := by
  rw [L.doubled_anchor]
  simpa using slide_twice (L.occ j) (-L.radius j)

theorem chart_anchor (j : L.ParentId) (t : ℝ) :
    chart (L.anchor j) t = frame j.val (t - (L.radius j : ℝ) / 2) := by
  have he := L.cuts.even _ (L.face j false).property
  change (((L.face j false).val / 2 : ℤ) : ℝ) +
    (if ternary j.val then t else -t) = _
  rw [← coord_integer he, face_val, coord]
  cases h : ternary j.val <;> simp [frame,h,start,stop] <;> ring

theorem chart_face (j : L.ParentId) (b : Bool) :
    chart (L.anchor j) (if b then (L.radius j : ℝ) else 0) = L.cut (L.face j b) := by
  rw [L.chart_anchor,cut,face_val,coord]
  cases b <;> cases h : ternary j.val <;> simp [frame,h,start,stop] <;> ring

/-- For an owned face the inward direction is the positive direction of the
cut frame at the initial endpoint and negative in parent coordinates at the
terminal endpoint. -/
theorem chart_owned {j : L.ParentId} {b : Bool} (h : L.owns j b) (t : ℝ) :
    chart (L.anchor j) ((if b then (L.radius j : ℝ) else 0) + t) =
      frame (L.face j b).val (if b then -t else t) := by
  have ht (x : ℝ) : chart (L.anchor j) (x + t) =
      chart (L.anchor j) x + (if ternary j.val then t else -t) := by
    cases e : ternary j.val <;> simp [chart,anchor,e] <;> ring
  rw [ht,L.chart_face,frame,L.owns_sign h,cut,coord]
  cases b <;> cases he : ternary j.val <;> simp

theorem chart_centre (j : L.ParentId) (b : Bool) (t : ℝ) :
    chart (L.anchor j) (((L.radius j : ℝ) + L.offset (j,b)) / 2 + t) =
      frame (L.centre (j,b)) t := by
  rw [L.chart_anchor,frame,frame,L.aligned]
  cases h : ternary j.val <;> simp [centre,occ,Occ.atOffset,h] <;> ring


/-- Type radius with sufficient room for all k-windows and for the requested
working interval, extended a physical distance z at either end. -/
structure Types (k : ℕ) (z : ℝ) where
  r : ℕ
  controls : L.n ≤ r
  reach : ∀ j : L.ParentId, (L.radius j).natAbs + k + L.s ≤ r
  spread : ∀ i j : L.ParentId, word ternary r (L.occ i) = word ternary r (L.occ j) →
    i.val < j.val → (i.val : ℝ) + 2 * (L.radius i : ℝ) + 4 * z < (j.val : ℝ)
  pos : 0 < z

theorem types_exist (k : ℕ) (z : ℝ) (hz : 0 < z) : Nonempty (L.Types k z) := by
  obtain ⟨m,hm⟩ := L.cuts.frequent.radius_bound
  obtain ⟨a,ha⟩ := exists_nat_gt (2 * (m : ℝ) + 4 * z)
  obtain ⟨r,hr,_,_,hs⟩ := ternary_quasiPeriodic.separated_types (m + k + L.s + L.n) a
  refine ⟨⟨r,by omega,?_,?_,hz⟩⟩
  · intro i
    have h := hm _ _ (L.parent i).2
    omega
  · intro i j he hij
    have hg := hs i.val j.val (tag_eq_iff.mpr (word_same he)) hij
    have hh : (i.val : ℝ) + a < j.val := by exact_mod_cast hg
    have hb := hm _ _ (L.parent i).2
    have hb' : (L.radius i : ℝ) ≤ m := by
      exact_mod_cast (show L.radius i ≤ (m : ℤ) by omega)
    linarith

def types (k : ℕ) (z : ℝ) (hz : 0 < z) : L.Types k z :=
  Classical.choice (L.types_exist k z hz)

namespace Types
variable {L} (T : L.Types k z)

abbrev Color := Set.range (fun j : L.ParentId => word ternary T.r (L.occ j))

def color (j : L.ParentId) : T.Color := ⟨word ternary T.r (L.occ j),j,rfl⟩

def rep (c : T.Color) : L.ParentId := c.property.choose

@[simp] theorem color_rep (c : T.Color) : T.color (T.rep c) = c :=
  Subtype.ext c.property.choose_spec

theorem finite : Finite T.Color := by infer_instance

theorem word_eq {i j : L.ParentId} (h : T.color i = T.color j) :
    word ternary T.r (L.occ i) = word ternary T.r (L.occ j) :=
  congrArg Subtype.val h

theorem radius_eq {i j : L.ParentId} (h : T.color i = T.color j) :
    L.radius i = L.radius j := by
  have hr := T.reach i
  have hs := word_same (word_shrink (T.word_eq h)
    (s := L.s + (L.radius i).natAbs) (by omega))
  exact radius_unique (L.cuts.rule.transfer_tile hs (L.parent i).2 le_rfl) (L.parent j).2

theorem plan_eq {i j : L.ParentId} (h : T.color i = T.color j) :
    L.plan i = L.plan j :=
  congrArg L.table (word_shrink (T.word_eq h) T.controls)

theorem offset_eq {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    L.offset (i,b) = L.offset (j,b) := by
  simp only [offset,T.plan_eq h]

theorem child_width_eq {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    L.width (i,b) = L.width (j,b) := by
  simp only [Selection.width,T.plan_eq h]

theorem parent_word {i j : L.ParentId} (h : T.color i = T.color j) :
    word ternary k (L.occ i) = word ternary k (L.occ j) := by
  have hr := T.reach i
  exact word_shrink (T.word_eq h) (by omega)


theorem centre_word {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    word ternary k ⟨L.centre (i,b),ternary (L.centre (i,b))⟩ =
      word ternary k ⟨L.centre (j,b),ternary (L.centre (j,b))⟩ := by
  rw [L.aligned,L.aligned]
  change word ternary k ((L.occ i).slide (L.offset (i,b))) =
    word ternary k ((L.occ j).slide (L.offset (j,b)))
  rw [← T.offset_eq h b]
  have hr := T.reach i
  have ho : (L.offset (i,b)).natAbs ≤ (L.radius i).natAbs := L.offset_bound _
  exact word_slide (T.word_eq h) (by omega)

theorem faceOffset_eq {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    L.faceOffset i b = L.faceOffset j b := by
  simp only [faceOffset,T.radius_eq h]

/-- Face window in the orientation inherited from the parent. -/
theorem facing_word {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    word ternary k ⟨(L.face i b).val,ternary i.val⟩ =
      word ternary k ⟨(L.face j b).val,ternary j.val⟩ := by
  change word ternary k ((L.occ i).slide (L.faceOffset i b)) =
    word ternary k ((L.occ j).slide (L.faceOffset j b))
  rw [← T.faceOffset_eq h b]
  have hr := T.reach i
  apply word_slide (T.word_eq h)
  cases b <;> simp [faceOffset] <;> omega

theorem canonical_word {x y : ℤ} (h : Same ternary k x y) :
    word ternary k ⟨x,ternary x⟩ = word ternary k ⟨y,ternary y⟩ := by
  apply Selectors.word_eq.mpr
  refine ⟨h.parity,?_⟩
  intro i hi
  rcases h with h | h
  · rw [h.center]
    cases he : ternary y
    · simpa [sign,sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))
    · simpa [sign] using h.2 i hi
  · rw [h.center]
    cases he : ternary y
    · simpa [sign] using h.2 i hi
    · simpa [sign,sub_eq_add_neg] using congrArg Bool.not (h.2 (-i) (by omega))

/-- The same cut window, oriented by the sign of the cut itself. -/
theorem face_word {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    word ternary k ⟨(L.face i b).val,ternary (L.face i b).val⟩ =
      word ternary k ⟨(L.face j b).val,ternary (L.face j b).val⟩ :=
  canonical_word (word_same (T.facing_word h b))

theorem owns_iff {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    L.owns i b ↔ L.owns j b := by
  have hr := T.reach i
  have ho : (L.faceOffset i b).natAbs ≤ T.r := by
    cases b <;> simp [faceOffset] <;> omega
  rw [owns,owns,(Selectors.word_eq.mp (T.word_eq h)).2 _ ho,T.faceOffset_eq h b]

def width (c : T.Color) : ℝ := (L.radius (T.rep c) : ℝ)

theorem width_pos (c : T.Color) : 0 < T.width c := by
  unfold width
  exact_mod_cast (L.radius_pos (T.rep c))

theorem width_dyadic (c : T.Color) : T.width c ∈ Charts.dyad := by
  simp [width]

theorem width_eq {i : L.ParentId} {c : T.Color} (h : T.color i = c) :
    T.width c = (L.radius i : ℝ) :=
  congrArg Int.cast (T.radius_eq ((T.color_rep c).trans h.symm))

@[simp] theorem width_color (i : L.ParentId) :
    T.width (T.color i) = (L.radius i : ℝ) := T.width_eq rfl

abbrev Parents (c : T.Color) := {j : L.ParentId // T.color j = c}

def C (c : T.Color) : Set Site := {p | ∃ j, T.color j = c ∧ L.anchor j = p}

theorem mem_C (c : T.Color) (p : Site) : p ∈ T.C c ↔
    ∃ j, T.color j = c ∧ L.anchor j = p := Iff.rfl

theorem anchor_mem {i : L.ParentId} {c : T.Color} (h : T.color i = c) :
    L.anchor i ∈ T.C c := ⟨i,h,rfl⟩

theorem anchor_injective {i j : L.ParentId} (h : T.color i = T.color j)
    (ha : L.anchor i = L.anchor j) : i = j := by
  have he := L.slide_anchor i
  rw [T.radius_eq h,ha,L.slide_anchor] at he
  exact Subtype.ext (congrArg Occ.site he.symm)

def equiv (c : T.Color) : T.Parents c ≃ T.C c :=
  Equiv.ofBijective (fun j => ⟨L.anchor j.val,T.anchor_mem j.property⟩) (by
    constructor
    · intro i j e
      exact Subtype.ext (T.anchor_injective (i.property.trans j.property.symm)
        (congrArg Subtype.val e))
    · intro p
      obtain ⟨j,hj,he⟩ := p.property
      exact ⟨⟨j,hj⟩,Subtype.ext he⟩)

@[simp] theorem equiv_apply (c : T.Color) (i : T.Parents c) :
    (T.equiv c i).val = L.anchor i.val := rfl

@[simp] theorem anchor_symm (c : T.Color) (p : T.C c) :
    L.anchor (((T.equiv c).symm p).val) = p.val :=
  congrArg Subtype.val ((T.equiv c).apply_symm_apply p)


/-- The rule reads just twice the type radius at the oriented initial face.
A match forces the whole parent, including its radius and orientation. -/
theorem transfer_anchor {i : L.ParentId} {p : Site}
    (he : word ternary (2 * T.r) (doubled (L.anchor i)) =
      word ternary (2 * T.r) (doubled p)) :
    ∃ j : L.ParentId, T.color j = T.color i ∧ L.anchor j = p := by
  have hr := T.reach i
  let q := (doubled p).slide (L.radius i)
  have hw : word ternary T.r (L.occ i) = word ternary T.r q := by
    have hs := word_slide he (i := L.radius i) (s := T.r) (by omega)
    rwa [L.slide_anchor] at hs
  have ho : ternary q.site = q.pos := by
    rw [← sign_center, ← (Selectors.word_eq.mp hw).2 0 (by simp)]
    exact (sign_center ..).mpr (L.parent i).1
  have hs := word_same (word_shrink hw (s := L.s + (L.radius i).natAbs) (by omega))
  have hn := L.cuts.rule.transfer_tile hs (L.parent i).2 le_rfl
  let j : L.ParentId := ⟨q.site,L.radius i,hn⟩
  have hj : L.occ j = q := by
    change Occ.mk q.site (ternary q.site) = q
    rw [ho]
  have hd : L.radius j = L.radius i := radius_unique (L.parent j).2 hn
  refine ⟨j,Subtype.ext ?_,doubled_injective ?_⟩
  · change word ternary T.r (L.occ j) = word ternary T.r (L.occ i)
    rw [hj,hw]
  · rw [L.doubled_anchor,hj,hd]
    exact slide_twice _ _

theorem rule (c : T.Color) : WindowRule ternary (2 * T.r) (T.C c) := by
  have imp (p q : Site) (e : word ternary (2 * T.r) (doubled p) =
      word ternary (2 * T.r) (doubled q)) : p ∈ T.C c → q ∈ T.C c := by
    rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj,hq⟩ := T.transfer_anchor e
    exact ⟨j,hj.trans hi,hq⟩
  exact fun p q e => ⟨imp p q e, imp q p e.symm⟩

/-- In physical coordinates the working interval extends z past both cuts. -/
theorem chart_bounds {c : T.Color} {i : L.ParentId} (hi : T.color i = c)
    {t : ℝ} (ht : t ∈ Set.Ioo (-z) (T.width c + z)) :
    (i.val : ℝ) / 2 - T.width c / 2 - z < chart (L.anchor i) t ∧
    chart (L.anchor i) t < (i.val : ℝ) / 2 + T.width c / 2 + z := by
  rw [L.chart_anchor,← T.width_eq hi,frame]
  obtain ⟨ha,hb⟩ := ht
  split <;> constructor <;> linarith

theorem chart_lt {c : T.Color} {i j : L.ParentId} (hi : T.color i = c)
    (hj : T.color j = c) (hij : i.val < j.val) {t u : ℝ}
    (ht : t ∈ Set.Ioo (-z) (T.width c + z)) (hu : u ∈ Set.Ioo (-z) (T.width c + z)) :
    chart (L.anchor i) t < chart (L.anchor j) u := by
  have hg := T.spread i j (T.word_eq (hi.trans hj.symm)) hij
  rw [← T.width_eq hi] at hg
  linarith [(T.chart_bounds hi ht).2, (T.chart_bounds hj hu).1]

theorem sep (c : T.Color) : Separated (T.C c) (Set.Ioo (-z) (T.width c + z)) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ t ht u hu e
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact ((T.chart_lt hi hj h ht hu).ne e).elim
  · exact congrArg L.anchor (Subtype.ext h)
  · exact ((T.chart_lt hj hi h hu ht).ne e.symm).elim

end Types

#print axioms ownedEquiv
#print axioms chart_anchor
#print axioms chart_owned
#print axioms chart_centre
#print axioms types_exist
#print axioms Types.centre_word
#print axioms Types.face_word
#print axioms Types.owns_iff
#print axioms Types.equiv
#print axioms Types.rule
#print axioms Types.sep

end
end K2179.Spacing.Selection

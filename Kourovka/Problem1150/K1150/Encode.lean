import K1150.Defs

/-! Recovering the bounded label of a prescribed isomorphism. -/
set_option autoImplicit false
noncomputable section
namespace K1150
universe w
variable {G : Type w} [AddCommGroup G] {n : ℕ} {X Y : AddSubgroup G}

def graph (h : X ≃+ Y) : AddSubgroup (G × G) where
  carrier := {z | ∃ x : X, x.val = z.1 ∧ (h x).val = z.2}
  zero_mem' := ⟨0, rfl, by rw [map_zero]; rfl⟩
  add_mem' := by
    rintro z z' ⟨a,ha,ka⟩ ⟨b,hb,kb⟩
    refine ⟨a+b, ?_, ?_⟩
    · exact congrArg₂ (· + ·) ha hb
    · rw [map_add]; exact congrArg₂ (· + ·) ka kb
  neg_mem' := by
    rintro z ⟨a,ha,ka⟩
    refine ⟨-a, congrArg Neg.neg ha, ?_⟩
    rw [map_neg]; exact congrArg Neg.neg ka

theorem graph_fst {h : X ≃+ Y} {z z' : G × G}
    (hz : z ∈ graph h) (hz' : z' ∈ graph h) (he : z.1 = z'.1) : z = z' := by
  obtain ⟨a,ha,ka⟩ := hz
  obtain ⟨b,hb,kb⟩ := hz'
  have hab : a = b := Subtype.ext (ha.trans (he.trans hb.symm))
  subst b
  exact Prod.ext he (ka.symm.trans kb)

theorem graph_snd {h : X ≃+ Y} {z z' : G × G}
    (hz : z ∈ graph h) (hz' : z' ∈ graph h) (he : z.2 = z'.2) : z = z' := by
  obtain ⟨a,ha,ka⟩ := hz
  obtain ⟨b,hb,kb⟩ := hz'
  have hab : a = b := h.injective (Subtype.ext (ka.trans (he.trans kb.symm)))
  subst b
  exact Prod.ext (ha.symm.trans hb) he

def scaleIn (hx : multiples n G ≤ X) : G →+ X where
  toFun := fun x => ⟨n • x, hx ⟨x,rfl⟩⟩
  map_zero' := Subtype.ext (smul_zero n)
  map_add' := fun x y => Subtype.ext (smul_add n x y)

def extend (hx : multiples n G ≤ X) (h : X ≃+ Y) : G →+ G :=
  Y.subtype.comp (h.toAddMonoidHom.comp (scaleIn hx))

theorem extend_val (hx : multiples n G ≤ X) (h : X ≃+ Y) (x : X) :
    extend hx h x.val = n • (h x).val := by
  have he : scaleIn hx x.val = n • x := Subtype.ext rfl
  change (h (scaleIn hx x.val)).val = _
  rw [he, map_nsmul]
  rfl

theorem scalar (hx : multiples n G ≤ X) (hy : multiples n G ≤ Y) (h : X ≃+ Y) (x : G) :
    extend hy h.symm (extend hx h x) = n • n • x := by
  change extend hy h.symm (h (scaleIn hx x)).val = _
  rw [extend_val, h.symm_apply_apply]
  rfl

theorem subgraph (hx : multiples n G ≤ X) (hy : multiples n G ≤ Y) (h : X ≃+ Y) :
    lower n (extend hx h) (extend hy h.symm) ≤ graph h := by
  rintro z ⟨a,b,ha,hb⟩
  refine ⟨scaleIn hx a + h.symm (scaleIn hy b), ha, ?_⟩
  rw [map_add, h.apply_symm_apply]
  exact hb

theorem encode (hx : multiples n G ≤ X) (hy : multiples n G ≤ Y) (h : X ≃+ Y) :
    ∃ t : Triple n G, Matches X Y t ∧ Represents h t := by
  let u := extend hx h
  let v := extend hy h.symm
  let L := lower n u v
  let π := QuotientAddGroup.mk' L
  let t : Triple n G := ⟨u,v,(graph h).map π⟩
  have hL : L ≤ graph h := subgraph hx hy h
  have iffT (z : G × G) : selected t z ↔ z ∈ graph h := by
    change π z ∈ (graph h).map π ↔ _
    constructor
    · rintro ⟨w, hw, he⟩
      have hz : z - w ∈ L := (QuotientAddGroup.eq_zero_iff _).mp (show π (z-w) = 0 by
        rw [map_sub, he, sub_self])
      simpa using (graph h).add_mem (hL hz) hw
    · exact fun hz => ⟨z,hz,rfl⟩
  refine ⟨t, ⟨?_,?_,?_⟩, iffT⟩
  · refine ⟨fun x => ⟨scalar hx hy h x, scalar hy hx h.symm x⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ hz e => graph_fst (hL hz) (graph h).zero_mem e
    · exact fun _ hz e => graph_snd (hL hz) (graph h).zero_mem e
    · intro z hz
      obtain ⟨x,hx',hy'⟩ := (iffT z).mp hz
      change u z.1 = n • z.2 ∧ v z.2 = n • z.1
      rw [← hx', ← hy']
      exact ⟨extend_val hx h x, by
        change extend hy h.symm (h x).val = _
        rw [extend_val, h.symm_apply_apply]⟩
    · rintro z hz ⟨l,hl,e⟩
      exact (graph_fst (hL hl) ((iffT z).mp hz) e) ▸ (show l ∈ L from hl)
    · rintro z hz ⟨l,hl,e⟩
      exact (graph_snd (hL hl) ((iffT z).mp hz) e) ▸ (show l ∈ L from hl)
  · intro x
    constructor
    · intro he
      exact ⟨(x,(h ⟨x,he⟩).val), (iffT _).mpr ⟨⟨x,he⟩, rfl, rfl⟩, by simp⟩
    · rintro ⟨z,hz,he⟩
      obtain ⟨a,ha,_⟩ := (iffT z).mp hz
      have hm : z.1 ∈ X := ha ▸ a.property
      simpa using X.add_mem (hx he) hm
  · intro y
    constructor
    · intro he
      let b : Y := ⟨y,he⟩
      exact ⟨((h.symm b).val,y), (iffT _).mpr ⟨h.symm b,rfl,by rw [h.apply_symm_apply]⟩, by simp⟩
    · rintro ⟨z,hz,he⟩
      obtain ⟨a,_,ha⟩ := (iffT z).mp hz
      have hm : z.2 ∈ Y := ha ▸ (h a).property
      simpa using Y.add_mem (hy he) hm

end K1150

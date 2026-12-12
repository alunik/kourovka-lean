import K1150.Defs

/-! The bounded part of a label determines one graph. -/
set_option autoImplicit false
noncomputable section
namespace K1150
universe w
variable {G : Type w} [AddCommGroup G] {n : ℕ} {X Y : AddSubgroup G}

def rel (t : Triple n G) : AddSubgroup (G × G) :=
  t.2.2.comap (QuotientAddGroup.mk' (lower n t.1 t.2.1))

theorem lower_le (t : Triple n G) : lower n t.1 t.2.1 ≤ rel t := by
  intro z hz
  change QuotientAddGroup.mk' (lower n t.1 t.2.1) z ∈ t.2.2
  have eq : QuotientAddGroup.mk' (lower n t.1 t.2.1) z = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hz
  rw [eq]
  exact t.2.2.zero_mem

theorem killed (t : Triple n G) (h : Valid t) : HasBound t := by
  intro s hs
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (lower n t.1 t.2.1) s
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  have hz := (h.2.2.2.1 z hs).1
  exact ⟨z.1, 0, by simp, by simpa using hz⟩

def Good (X Y : AddSubgroup G) (T : AddSubgroup (G × G)) : Prop :=
  (∀ z ∈ T, z.1 = 0 → z = 0) ∧
  (∀ z ∈ T, z.2 = 0 → z = 0) ∧
  (∀ x, x ∈ X ↔ ∃ z ∈ T, z.1 = x) ∧
  (∀ y, y ∈ Y ↔ ∃ z ∈ T, z.2 = y)

theorem good_of_matches {t : Triple n G} (h : Matches X Y t) : Good X Y (rel t) := by
  rcases h with ⟨⟨_,hl,hr,_,ql,qr⟩,ex,ey⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz e
    exact hl z (ql z hz ⟨0, (lower n t.1 t.2.1).zero_mem, e.symm⟩) e
  · intro z hz e
    exact hr z (qr z hz ⟨0, (lower n t.1 t.2.1).zero_mem, e.symm⟩) e
  · intro x
    rw [ex x]
    constructor
    · rintro ⟨z,hz,a,ha⟩
      have hl' : (n • a, t.1 a) ∈ lower n t.1 t.2.1 := ⟨a, 0, by simp⟩
      refine ⟨(n • a, t.1 a) + z, (rel t).add_mem (lower_le t hl') hz, ?_⟩
      change n • a + z.1 = x
      rw [ha, sub_add_cancel]
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z, hz, by rw [sub_self]; exact (multiples n G).zero_mem⟩
  · intro y
    rw [ey y]
    constructor
    · rintro ⟨z,hz,b,hb⟩
      have hl' : (t.2.1 b, n • b) ∈ lower n t.1 t.2.1 := ⟨0, b, by simp⟩
      refine ⟨(t.2.1 b, n • b) + z, (rel t).add_mem (lower_le t hl') hz, ?_⟩
      change n • b + z.2 = y
      rw [hb, sub_add_cancel]
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z, hz, by rw [sub_self]; exact (multiples n G).zero_mem⟩

theorem decode {t : Triple n G} (ht : Matches X Y t) :
    ∃ h : X ≃+ Y, Represents h t := by
  let T := rel t
  obtain ⟨h₁,h₂,ex,ey⟩ := good_of_matches ht
  let a : T →+ X := {
    toFun := fun z => ⟨z.val.1, (ex _).2 ⟨z.val,z.property,rfl⟩⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let b : T →+ Y := {
    toFun := fun z => ⟨z.val.2, (ey _).2 ⟨z.val,z.property,rfl⟩⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have ba : Function.Bijective a := by
    constructor
    · intro z z' he
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact h₁ _ (T.sub_mem z.property z'.property)
        (sub_eq_zero.mpr (congrArg Subtype.val he))
    · intro x
      obtain ⟨z,hz,he⟩ := (ex x.val).mp x.property
      exact ⟨⟨z,hz⟩, Subtype.ext he⟩
  have bb : Function.Bijective b := by
    constructor
    · intro z z' he
      apply Subtype.ext
      apply sub_eq_zero.mp
      exact h₂ _ (T.sub_mem z.property z'.property)
        (sub_eq_zero.mpr (congrArg Subtype.val he))
    · intro y
      obtain ⟨z,hz,he⟩ := (ey y.val).mp y.property
      exact ⟨⟨z,hz⟩, Subtype.ext he⟩
  let ea := AddEquiv.ofBijective a ba
  let eb := AddEquiv.ofBijective b bb
  refine ⟨ea.symm.trans eb, ?_⟩
  intro z
  constructor
  · intro hz
    let w : T := ⟨z,hz⟩
    refine ⟨ea w, rfl, ?_⟩
    change (eb (ea.symm (ea w))).val = z.2
    rw [ea.symm_apply_apply]
    rfl
  · rintro ⟨x,hx,hy⟩
    let w := ea.symm x
    have hw : w.val = z := by
      apply Prod.ext
      · change (ea (ea.symm x)).val = z.1
        rw [ea.apply_symm_apply, hx]
      · exact hy
    rw [← hw]
    exact w.property

theorem unique_iso {t : Triple n G} {h k : X ≃+ Y}
    (hh : Represents h t) (hk : Represents k t) : h = k := by
  ext x
  obtain ⟨x',e,f⟩ := (hk (x.val,(h x).val)).mp ((hh _).mpr ⟨x,rfl,rfl⟩)
  have he : x' = x := Subtype.ext e
  subst x'
  exact f.symm

end K1150

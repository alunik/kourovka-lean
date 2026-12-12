import K855.Statement
import K855.Residual
import K855.Detect
import K855.Law

noncomputable section
namespace K855
universe u
variable {A B C D : QVar.{u}}

theorem small_one : Small (1 : QVar.{u}) := by
  refine ⟨FreeGroup.of 0, FreeGroup.of_ne_one _, ?_⟩
  intro G _ h _
  exact @Subsingleton.elim G h _ _

theorem small_mul (ha : Small A) (hb : Small B) : Small (A * B) :=
  small_ext ha hb

theorem small_sub (h : Incl A B) (hb : Small B) : Small A := by
  obtain ⟨w, hw, he⟩ := hb
  exact ⟨w, hw, fun G _ hg => he G (h G hg)⟩

theorem grade_strict (hc : Small C) (hn : ¬ Incl B D)
    (h : Incl (A * B) (C * D)) : grade A < grade C := by
  obtain ⟨w, hw, he, eq⟩ := grade_spec hc
  obtain ⟨Y, _, hy, t, ht, ne⟩ := not_incl hn
  have ht' : SClass B D (res D Y) :=
    ⟨Y, _, (res D Y).subtype, hy, Subgroup.subtype_injective _, fun x => x.property⟩
  letI : Nontrivial (res D Y) :=
    ⟨⟨⟨t, ht⟩, 1, fun e => ne (congrArg Subtype.val e)⟩⟩
  have ha : Law A w := by
    intro X _ hx
    let j : X →* (X ≀ᵣ ↥(res D Y)) :=
      { toFun := fun x => ⟨fun _ => x, 1⟩
        map_one' := rfl
        map_mul' := by intro a b; ext <;> simp }
    exact he X (QVar.sub (residual_wreath hn h hx ht') j
      (fun a b e => congrArg (fun z => z.left 1) e))
  by_contra! le
  have e : weight w = grade A := le_antisymm (eq.trans_le le) (grade_le hw ha)
  obtain ⟨X, _, hx, _, fail⟩ := split_law hw ha e
  obtain ⟨g, hg⟩ := fail (res D Y)
  exact hg (he _ (QVar.sg (residual_wreath hn h hx ht') (RestrictedWreath X (res D Y))) g)


theorem left_reflect (ha : Small A) (h : Incl (A * B) (A * D)) : Incl B D := by
  by_contra hn
  exact (Nat.lt_irrefl _) (grade_strict ha hn h)

theorem cancel_left (ha : Small A) (h : A * B = A * D) : B = D :=
  Incl.antisymm (left_reflect ha (by rw [h]; exact fun _ _ hp => hp))
    (left_reflect ha (by rw [h]; exact fun _ _ hp => hp))

theorem cancel_right (hd : Small D) (h : A * D = C * D) : A = C :=
  Incl.antisymm (right_reflect (pattern_of_small hd) (by rw [h]; exact fun _ _ hp => hp))
    (right_reflect (pattern_of_small hd) (by rw [h]; exact fun _ _ hp => hp))

theorem grade_left (ha : Small A) (hb : Small B) (hne : B ≠ 1) :
    grade A < grade (A * B).holds := by
  have hn : ¬ Incl B 1 := fun h => hne (trivial_iff.mpr h)
  exact grade_strict (small_mul ha hb) hn (by rw [mul_one]; exact fun _ _ hp => hp)

theorem right_atom (ha : Small A) (hb : Indecomposable B) (hd : Small D) (nd : D ≠ 1)
    (e : A * B = C * D) : Incl B D := by
  by_contra hn
  have h : Incl (A * B) (C * D) := by rw [e]; exact fun _ _ hp => hp
  have h' : Incl (C * D) (A * B) := by rw [e]; exact fun _ _ hp => hp
  have p := pattern_of_small hd
  have cf : C = A * betweenQ B D :=
    factor_eq p hn e (fun _ _ _ hu =>
      detect (splitting ha) (to_factor p h') (from_factor hn h) hu)
  rw [cf, mul_assoc] at e
  have be := cancel_left ha e
  exact (hb.2.2 _ _ (small_sub between_le hb.1) hd be.symm).elim (between_ne hn) nd

theorem cancel_atoms (ha : Small A) (hc : Small C)
    (hb : Indecomposable B) (hd : Indecomposable D) (e : A * B = C * D) :
    A = C ∧ B = D := by
  have eq := Incl.antisymm (right_atom ha hb hd.1 hd.2.1 e)
    (right_atom hc hd hb.1 hb.2.1 e.symm)
  subst D
  exact ⟨cancel_right hb.1 e, rfl⟩

end K855


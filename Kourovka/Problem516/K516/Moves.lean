import K516.Effective
import K516.Words

/-!
Enumerate homomorphisms out of a fixed finite presentation by tuples of codes for
the generator images. Testing the relators and the four marked image equations
uses only semidecidable equality in the target.
-/

noncomputable section
namespace K516
namespace Moves

variable {G H : Type} [Group G] [Group H] {m : ℕ} (E : Effective H)

private def eval (a : Fin m → ℕ) : FreeGroup (Fin m) →* H :=
  FreeGroup.lift (fun i => E.decode (a i))

/-- A single fixed word has a computable image code, uniformly in the tuple. -/
private theorem eval_code (r : FreeGroup (Fin m)) :
    ∃ f : (Fin m → ℕ) → ℕ, Computable f ∧ ∀ a, E.decode (f a) = eval E a r := by
  induction r using FreeGroup.induction_on with
  | one =>
    obtain ⟨u, hu⟩ := E.onto 1
    exact ⟨fun _ => u, Computable.const u, fun a => hu.trans (map_one _).symm⟩
  | of i =>
    refine ⟨fun a => a i, Computable.fin_app.comp Computable.id (Computable.const i), ?_⟩
    intro a
    exact FreeGroup.lift_apply_of.symm
  | inv_of i ih =>
    obtain ⟨f, hf, h⟩ := ih
    exact ⟨fun a => E.inv (f a), E.inv_c.comp hf, fun a => by rw [E.decode_inv, h, map_inv]⟩
  | mul u v hu hv =>
    obtain ⟨f, hf, h⟩ := hu
    obtain ⟨g, hg, k⟩ := hv
    exact ⟨fun a => E.mul (f a) (g a), E.mul_c.comp hf hg,
      fun a => by rw [E.decode_mul, h, k, map_mul]⟩

variable (P : Group.Presentation G (Fin m))

private def Good (a : Fin m → ℕ) : Prop :=
  ∀ r : P.rel, eval E a r.val = 1

private theorem good_re (hP : P.rel.Finite) : REPred (Good E P) := by
  let _ := hP.fintype
  obtain ⟨u, hu⟩ := E.onto 1
  apply re_forall_finite (p := fun a (r : P.rel) => eval E a r.val = 1)
  intro r
  obtain ⟨f, hf, h⟩ := eval_code E r.val
  refine (re_comp (f := fun a => (f a, u)) E.eq_re (hf.pair (Computable.const u))).of_eq ?_
  intro a
  rw [h, hu]

private theorem ker_le (a : Fin m → ℕ) (ha : Good E P a) :
    P.lift.ker ≤ (eval E a).ker := by
  rw [P.ker_lift]
  exact Subgroup.normalClosure_le_normal (fun r hr => ha ⟨r, hr⟩)

private def hom (a : Fin m → ℕ) (ha : Good E P a) : G →* H :=
  P.lift.liftOfSurjective P.lift_surjective ⟨eval E a, ker_le E P a ha⟩

private theorem hom_lift (a : Fin m → ℕ) (ha : Good E P a) (r : FreeGroup (Fin m)) :
    hom E P a ha (P.lift r) = eval E a r :=
  P.lift.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv P.lift_surjective)
    ⟨eval E a, ker_le E P a ha⟩ r

/-- Every homomorphism is accounted for, regardless of nonuniqueness of codes. -/
private theorem covers (f : G →* H) :
    ∃ a, ∃ ha : Good E P a, hom E P a ha = f := by
  choose a h using fun i => E.onto (f (P.val i))
  have e : eval E a = f.comp P.lift := by
    apply FreeGroup.ext_hom
    intro i
    simpa only [eval, Group.Generators.lift, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
      using h i
  have ha : Good E P a := by
    intro r
    rw [e, MonoidHom.comp_apply, P.lift_rel_eq_one r.property, map_one]
  refine ⟨a, ha, MonoidHom.ext ?_⟩
  intro g
  obtain ⟨r, rfl⟩ := P.lift_surjective g
  rw [hom_lift, e, MonoidHom.comp_apply]

private abbrev Move := (ℕ × ℕ) × ℕ × (ℕ × ℕ)

/-- A constant source element has a fixed preimage word in the presentation. -/
private theorem constant_code (g : G) :
    ∃ f : Move × (Fin m → ℕ) → ℕ, Computable f ∧
      ∀ z (ha : Good E P z.2), E.decode (f z) = hom E P z.2 ha g := by
  obtain ⟨r, rfl⟩ := P.lift_surjective g
  obtain ⟨f, hf, h⟩ := eval_code E r
  exact ⟨fun z => f z.2, hf.comp Computable.snd,
    fun z ha => (h z.2).trans (hom_lift E P z.2 ha r).symm⟩

private theorem eq_re {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : REPred fun a => E.decode (f a) = E.decode (g a) :=
  re_comp (f := fun a => (f a, g a)) E.eq_re (hf.pair hg)

private def marked (v w : ℕ → G) (x y : G) (t : Move) (f : G →* H) : Prop :=
  E.decode t.1.1 = f (v t.2.1) ∧ E.decode t.1.2 = f (w t.2.1) ∧
    E.decode t.2.2.1 = f x ∧ E.decode t.2.2.2 = f y

/-- All four output codes are total computable functions of the proposed move
and tuple. Their interpretation as homomorphism images uses the relator tests. -/
private theorem valid_re (hP : P.rel.Finite) {v w : ℕ → G}
    (hv : WordSequence v) (hw : WordSequence w) (x y : G) :
    REPred fun z : Move × (Fin m → ℕ) =>
      ∃ ha : Good E P z.2, marked E v w x y z.1 (hom E P z.2 ha) := by
  let φ := fun z : Move × (Fin m → ℕ) => hom E P z.2
  let n := fun z : Move × (Fin m → ℕ) => z.1.2.1
  have hn : Computable n := Computable.fst.comp (Computable.snd.comp Computable.fst)
  obtain ⟨cv, hv', sv⟩ := hv.realize E φ (constant_code E P) n hn
  obtain ⟨cw, hw', sw⟩ := hw.realize E φ (constant_code E P) n hn
  obtain ⟨cx, hx', sx⟩ := constant_code E P x
  obtain ⟨cy, hy', sy⟩ := constant_code E P y
  have rv := eq_re E (f := fun z : Move × (Fin m → ℕ) => z.1.1.1)
    (Computable.fst.comp (Computable.fst.comp Computable.fst)) hv'
  have rw' := eq_re E (f := fun z : Move × (Fin m → ℕ) => z.1.1.2)
    (Computable.snd.comp (Computable.fst.comp Computable.fst)) hw'
  have rx := eq_re E (f := fun z : Move × (Fin m → ℕ) => z.1.2.2.1)
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))) hx'
  have ry := eq_re E (f := fun z : Move × (Fin m → ℕ) => z.1.2.2.2)
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))) hy'
  have rg := re_comp (f := fun z : Move × (Fin m → ℕ) => z.2) (good_re E P hP) Computable.snd
  refine (re_and rg (re_and rv (re_and rw' (re_and rx ry)))).of_eq ?_
  intro z
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rw [sv z ha, sw z ha, sx z ha, sy z ha] at h
    exact h
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rw [sv z ha, sw z ha, sx z ha, sy z ha]
    exact h

end Moves

open Moves in
/-- Moves labelled by two computable word sequences form a recursively enumerable relation. -/
theorem moves_re {G H : Type} [Group G] [Group H] [Group.IsFinitelyPresented G]
    (E : Effective H) {v w : ℕ → G} (hv : WordSequence v) (hw : WordSequence w) (x y : G) :
    REPred fun t : (ℕ × ℕ) × ℕ × (ℕ × ℕ) => ∃ f : G →* H,
      E.decode t.1.1 = f (v t.2.1) ∧ E.decode t.1.2 = f (w t.2.1) ∧
      E.decode t.2.2.1 = f x ∧ E.decode t.2.2.2 = f y := by
  obtain ⟨m, P, hP⟩ :=
    Group.Presentation.isFinitelyPresented_iff_exists_finite_presentation.mp
      (inferInstance : Group.IsFinitelyPresented G)
  refine (re_exists (p := fun (t : Move) a =>
    ∃ ha : Good E P a, marked E v w x y t (hom E P a ha)) (valid_re E P hP hv hw x y)).of_eq ?_
  intro t
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨hom E P a ha, h⟩
  · rintro ⟨f, h⟩
    obtain ⟨a, ha, rfl⟩ := covers E P f
    exact ⟨a, ha, h⟩

end K516

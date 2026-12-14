import Mathlib

/-!
Every countable group can act freely on the fixed space of binary sequences.
Given an existing free action of a subgroup, the action of the overgroup can
be chosen to agree on the nose. The construction identifies orbit spaces
before transporting the regular action with continuum many copies.
-/

namespace K814

abbrev X := ℕ → Bool
abbrev P := Equiv.Perm X

def FreeOn (H : Subgroup P) : Prop :=
  ∀ g ∈ H, ∀ x : X, g x = x → g = 1

open Cardinal

private theorem sizeX : #X = 𝔠 := by
  simp [X]

private theorem sizeCopies (G : Type) [Group G] [Countable G] : #(G × X) = 𝔠 := by
  rw [mk_prod, lift_id, lift_id, sizeX,
    Cardinal.mul_eq_max_of_aleph0_le_right (mk_ne_zero G) aleph0_le_continuum,
    max_eq_right (mk_le_aleph0.trans aleph0_le_continuum)]

/-- A free action on a set of size continuum is a family of regular orbits indexed by X. -/
private theorem coordinates {A Y : Type} [Group A] [Countable A]
    (act : A →* Equiv.Perm Y)
    (free : ∀ a : A, ∀ y : Y, act a y = y → a = 1) (size : #Y = 𝔠) :
    ∃ e : (A × X) ≃ Y, ∀ a : A, ∀ p : A × X, e (a * p.1, p.2) = act a (e p) := by
  let _ : MulAction A Y := MulAction.compHom Y act
  let s := MulAction.orbitRel A Y
  let Ω := Quotient s
  let ev : A × Ω → Y := fun p => act p.1 p.2.out
  have cls (a : A) (q : Ω) : Quotient.mk s (act a q.out) = q := by
    have h : Quotient.mk s (act a q.out) = Quotient.mk s q.out :=
      Quotient.sound ⟨a, rfl⟩
    exact h.trans (Quotient.out_eq q)
  have bij : Function.Bijective ev := by
    constructor
    · rintro ⟨a,q⟩ ⟨b,r⟩ h
      change act a q.out = act b r.out at h
      have eq : q = r := (cls a q).symm.trans ((congrArg (Quotient.mk s) h).trans (cls b r))
      subst r
      have eg : b⁻¹ * a = 1 := free _ q.out (by
        rw [map_mul, Equiv.Perm.mul_apply, h, map_inv]
        exact (act b).symm_apply_apply _)
      exact Prod.ext (inv_mul_eq_one.mp eg).symm rfl
    · intro y
      let q : Ω := Quotient.mk s y
      have h : s.r y q.out := Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨a, ha⟩ := h
      exact ⟨(a,q), ha⟩
  let e := Equiv.ofBijective ev bij
  have prod : #A * #Ω = 𝔠 := by
    simpa only [mk_prod, lift_id] using (mk_congr e).trans size
  have maxeq : max #A #Ω = 𝔠 :=
    (Cardinal.mul_eq_max' (by rw [prod]; exact aleph0_le_continuum)).symm.trans prod
  have qo : #Ω = 𝔠 := by
    rcases le_total #A #Ω with h | h
    · rwa [max_eq_right h] at maxeq
    · rw [max_eq_left h] at maxeq
      exact False.elim ((mk_le_aleph0.trans_lt aleph0_lt_continuum).ne maxeq)
  obtain ⟨d⟩ := Cardinal.eq.mp (sizeX.trans qo.symm)
  refine ⟨(Equiv.prodCongr (Equiv.refl A) d).trans e, ?_⟩
  intro a p
  change act (a * p.1) (d p.2).out = act a (act p.1 (d p.2).out)
  rw [map_mul, Equiv.Perm.mul_apply]

private def regular (G : Type) [Group G] : G →* Equiv.Perm (G × X) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl X)
  map_one' := by
    apply Equiv.ext
    rintro ⟨g,x⟩
    exact Prod.ext (one_mul g) rfl
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨a,x⟩
    exact Prod.ext (mul_assoc g h a) rfl

private theorem regular_free {G : Type} [Group G] (g : G) (p : G × X)
    (h : regular G g p = p) : g = 1 := by
  have eq : g * p.1 = p.1 := congrArg Prod.fst h
  exact mul_right_cancel (eq.trans (one_mul p.1).symm)

private def transported {G : Type} [Group G] (e : (G × X) ≃ X) : G →* P where
  toFun g := e.permCongr (regular G g)
  map_one' := by
    apply Equiv.ext
    intro x
    simp only [map_one, Equiv.permCongr_apply, Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp only [map_mul, Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

private theorem transported_spec {G : Type} [Group G] (e : (G × X) ≃ X) :
    Function.Injective (transported e) ∧ FreeOn (transported e).range := by
  constructor
  · intro g h eq
    have eq' : regular G g = regular G h := e.permCongr.injective eq
    have h1 : g * 1 = h * 1 := congrArg (fun p : Equiv.Perm (G × X) => (p (1, default)).1) eq'
    simpa using h1
  · rintro _ ⟨g,rfl⟩ x hx
    have hg : g = 1 := regular_free g (e.symm x)
      (e.injective (show e (regular G g (e.symm x)) = e (e.symm x) from
        hx.trans (e.apply_symm_apply x).symm))
    rw [hg, map_one]

theorem initial {G : Type} [Group G] [Countable G] :
    ∃ f : G →* P, Function.Injective f ∧ FreeOn f.range := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((sizeCopies G).trans sizeX.symm)
  exact ⟨transported e, transported_spec e⟩

theorem enlarge {H : Subgroup P} (hf : FreeOn H) {G : Type} [Group G] [Countable G]
    (i : H →* G) (hi : Function.Injective i) :
    ∃ f : G →* P, Function.Injective f ∧ FreeOn f.range ∧ ∀ x, f (i x) = x.val := by
  have : Countable H := mk_le_aleph0_iff.mp ((mk_le_of_injective hi).trans mk_le_aleph0)
  obtain ⟨a, ha⟩ := coordinates ((regular G).comp i)
    (fun h p eq => hi ((regular_free (i h) p eq).trans (map_one i).symm)) (sizeCopies G)
  obtain ⟨b, hb⟩ := coordinates H.subtype
    (fun h x eq => Subtype.ext (hf h.val h.property x eq)) sizeX
  let e := a.symm.trans b
  have intertwine (h : H) (p : G × X) : e (regular G (i h) p) = h.val (e p) := by
    obtain ⟨q, rfl⟩ := a.surjective p
    change e (((regular G).comp i) h (a q)) = h.val (e (a q))
    rw [← ha]
    simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Subgroup.subtype_apply] using hb h q
  refine ⟨transported e, (transported_spec e).1, (transported_spec e).2, ?_⟩
  intro h
  apply Equiv.ext
  intro x
  change e (regular G (i h) (e.symm x)) = h.val x
  rw [intertwine, Equiv.apply_symm_apply]

end K814

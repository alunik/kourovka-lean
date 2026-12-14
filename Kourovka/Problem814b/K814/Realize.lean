import K814.Product

namespace K814

variable {G : Type} [Group G]

theorem realize_mark (h : LN G) (ext : Extends G)
    (r : G × Multiplicative ℤ → G × Multiplicative ℤ → Prop) (sr : ISeries r)
    (hr : ∀ x y : G, r (x,1) (y,1) ↔ R x y) (A : Subgroup G) (fg : A.FG) :
    ∃ c : G, (∀ a : A, Commute c a.val) ∧ ∀ a : A,
      (R c a.val ↔ r (1, Multiplicative.ofAdd 1) (a.val,1)) ∧
      (R a.val c ↔ r (a.val,1) (1, Multiplicative.ofAdd 1)) := by
  let D := A.prod (⊥ : Subgroup (Multiplicative ℤ))
  let B := A.prod (⊤ : Subgroup (Multiplicative ℤ))
  have inc : D ≤ B := fun x hx => ⟨hx.1,Subgroup.mem_top _⟩
  let i : D →* G := (MonoidHom.fst G (Multiplicative ℤ)).comp D.subtype
  have rep (x : D) : (i x, (1 : Multiplicative ℤ)) = x.val :=
    Prod.ext rfl (Subgroup.mem_bot.mp x.property.2).symm
  have inj : Function.Injective i := by
    intro x y he
    apply Subtype.ext
    rw [← rep x, ← rep y, he]
  have hfg : B.FG := fg.prod (Group.fg_def.mp inferInstance)
  obtain ⟨j,_,hj,hcomp⟩ := ext (ln_int h) r sr B hfg D (fg.prod Subgroup.FG.bot) inc
    i inj (fun x y => by rw [← hr,rep,rep])
  let m : B := ⟨(1,Multiplicative.ofAdd 1),A.one_mem,Subgroup.mem_top _⟩
  let d (a : A) : D := ⟨(a.val,1),a.property,Subgroup.one_mem _⟩
  let b (a : A) := Subgroup.inclusion inc (d a)
  have fix (a : A) : j (b a) = a.val := hj (d a)
  refine ⟨j m,?_,?_⟩
  · intro a
    rw [← fix a]
    apply Commute.map _ j
    show m * b a = b a * m
    apply Subtype.ext
    change (1,Multiplicative.ofAdd 1) * (a.val,1) = (a.val,1) * (1,Multiplicative.ofAdd 1)
    simp
  · intro a
    have h₁ := hcomp m (b a)
    have h₂ := hcomp (b a) m
    rw [fix] at h₁ h₂
    exact ⟨h₁,h₂⟩
end K814

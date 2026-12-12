import K2085.Quadratic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Pure
open Quadratic
open FreeGroup hiding map_inv map_mul map_one
variable {α : Type}

/-- The homomorphism supported on a designated triple of basis members. -/
def triple (a b c : α) (x y z : FreeGroup α) : FreeGroup α →* FreeGroup α :=
  lift (fun d => if d = a then x else if d = b then y else if d = c then z else of d)

section
variable {a b c : α} {x y z : FreeGroup α}

theorem triple_fst : triple a b c x y z (of a) = x := by
  simp only [triple,lift_apply_of,↓reduceIte]

theorem triple_snd (hab : a ≠ b) : triple a b c x y z (of b) = y := by
  simp only [triple,lift_apply_of,hab.symm,↓reduceIte]

theorem triple_thd (hac : a ≠ c) (hbc : b ≠ c) : triple a b c x y z (of c) = z := by
  simp only [triple,lift_apply_of,hac.symm,hbc.symm,↓reduceIte]

theorem triple_out (d : α) (ha : d ≠ a) (hb : d ≠ b) (hc : d ≠ c) :
    triple a b c x y z (of d) = of d := by
  simp only [triple,lift_apply_of,ha,hb,hc,↓reduceIte]

theorem triple_fixed (u : Word α) (ha : cnt u a = 0) (hb : cnt u b = 0) (hc : cnt u c = 0) :
    triple a b c x y z (mk u) = mk u := by
  induction u with
  | nil => exact map_one _
  | cons t u ih =>
    rw [cnt_zero] at ha hb hc
    have ht : triple a b c x y z (mk [t]) = mk [t] := by
      have h : triple a b c x y z (of t.1) = of t.1 :=
        triple_out t.1 (ha _ List.mem_cons_self) (hb _ List.mem_cons_self) (hc _ List.mem_cons_self)
      rcases t with ⟨d,s⟩
      cases s
      · change triple a b c x y z (of d)⁻¹ = (of d)⁻¹
        rw [map_inv,h]
      · exact h
    change triple a b c x y z (mk [t] * mk u) = mk [t] * mk u
    rw [map_mul,ht,ih]
    · exact (cnt_zero _ _).mpr fun d hd => ha d (List.mem_cons_of_mem t hd)
    · exact (cnt_zero _ _).mpr fun d hd => hb d (List.mem_cons_of_mem t hd)
    · exact (cnt_zero _ _).mpr fun d hd => hc d (List.mem_cons_of_mem t hd)

theorem triple_left {x' y' z' : FreeGroup α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : triple a b c x' y' z' x = of a)
    (hb : triple a b c x' y' z' y = of b)
    (hc : triple a b c x' y' z' z = of c) :
    Function.LeftInverse (triple a b c x' y' z') (triple a b c x y z) := by
  have he : (triple a b c x' y' z').comp (triple a b c x y z) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro d
    change triple a b c x' y' z' (triple a b c x y z (of d)) = of d
    by_cases hd : d = a
    · subst d; rw [triple_fst,ha]
    by_cases hd' : d = b
    · subst d; rw [triple_snd hab,hb]
    by_cases hd'' : d = c
    · subst d; rw [triple_thd hac hbc,hc]
    rw [triple_out d hd hd' hd'',triple_out d hd hd' hd'']
  intro g
  exact DFunLike.congr_fun he g
end

/-- The Nielsen change taking a square and a commutator to three squares.
The inverse formulas give a direct check on the free basis. -/
theorem three_squares (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : FreeGroup α ≃* FreeGroup α,
      e (mk (blockWord (Sum.inl a)) * mk (blockWord (Sum.inr (b,c)))) =
        mk (blockWord (Sum.inl a)) * mk (blockWord (Sum.inl b)) * mk (blockWord (Sum.inl c)) ∧
      ∀ u, cnt u a = 0 → cnt u b = 0 → cnt u c = 0 → e (mk u) = mk u := by
  let x := of a
  let y := of b
  let z := of c
  let e := triple a b c (x*x*y*y*z*y⁻¹*x⁻¹) (x*y) (z⁻¹*y⁻¹)
  let d := triple a b c (x*y*z*y⁻¹) (y*z⁻¹*y⁻¹*x⁻¹*y) (y⁻¹*x*y*z*y⁻¹*z⁻¹)
  have ed : Function.LeftInverse d e := by
    apply triple_left hab hac hbc
    all_goals
      simp only [x,y,z,map_mul,map_inv,triple_fst,triple_snd hab,triple_thd hac hbc]
      group
  have de : Function.LeftInverse e d := by
    apply triple_left hab hac hbc
    all_goals
      simp only [x,y,z,map_mul,map_inv,triple_fst,triple_snd hab,triple_thd hac hbc]
      group
  let E : FreeGroup α ≃* FreeGroup α :=
    { toFun := e
      invFun := d
      left_inv := ed
      right_inv := de
      map_mul' := map_mul e }
  refine ⟨E,?_,triple_fixed⟩
  change e (mk (blockWord (Sum.inl a)) * mk (blockWord (Sum.inr (b,c)))) = _
  simp only [sq_mk,comm_mk,map_mul,map_inv,e,triple_fst,triple_snd hab,triple_thd hac hbc,x,y,z]
  group

end K2085.Pure

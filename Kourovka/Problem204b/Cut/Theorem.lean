import Cut.Ambient

namespace Cut

/-- The preimage of the rotation subgroup of A₄. -/
def rotations : Subgroup G where
  carrier := {g | g.s = .o}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.s = .o at ha
    change b.s = .o at hb
    change smulS a.s (twist a.r b.s) = .o
    rw [ha,hb]
    cases a.r <;> rfl
  inv_mem' {a} ha := by
    change a.s = .o at ha
    have e := congrArg G.s (inv_mul_cancel a)
    change smulS (a⁻¹).s (twist (a⁻¹).r a.s) = .o at e
    have h : ∀ (s : Sign) (r : Rot), smulS s (twist r .o) = s := by decide
    rw [ha,h] at e
    exact e

def rotationsEquiv : rotations ≃ N × Rot where
  toFun g := (g.val.n,g.val.r)
  invFun p := ⟨⟨p.1,.o,p.2⟩,rfl⟩
  left_inv g := by
    apply Subtype.ext
    exact G.ext rfl (show g.val.s = .o from g.property).symm rfl
  right_inv _ := rfl

theorem cardRotations : Nat.card rotations = 3 ^ 17 := by
  rw [Nat.card_congr rotationsEquiv,Nat.card_prod,cardN,cardRot]
  rfl

theorem indexRotations : rotations.index = 4 := by
  have e := rotations.index_mul_card
  rw [cardRotations,cardG] at e
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3^17) e

def P : Sylow 3 G :=
  (IsPGroup.of_card cardRotations).toSylow (by rw [indexRotations]; decide)

theorem rotations_not_cut : ¬ IsCut rotations := by
  intro h
  let x : rotations := ⟨witness,rfl⟩
  have h9 : x ^ 9 = 1 := by
    apply Subtype.ext
    exact inc_ninth witness.n
  have back : (x^4)^7 = x := by
    rw [← pow_mul, pow_eq_pow_mod _ h9]
    change x^1 = x
    rw [pow_one]
  have e : Subgroup.zpowers x = Subgroup.zpowers (x^4) := by
    apply le_antisymm
    · apply Subgroup.zpowers_le.mpr
      have hm := (Subgroup.zpowers (x^4)).pow_mem (Subgroup.mem_zpowers (x^4)) 7
      rw [back] at hm
      exact hm
    · exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) 4)
  rcases h x (x^4) e with c | c
  · obtain ⟨k,ek⟩ := isConj_iff.mp c
    have eqG := congrArg rotations.subtype (mul_inv_eq_iff_eq_mul.mp ek)
    simp only [map_mul,map_pow] at eqG
    apply witness_bad k.val k.property
    rw [fourth_pow]
    exact eqG
  · obtain ⟨k,ek⟩ := isConj_iff.mp c
    have eqG := congrArg rotations.subtype (eq_inv_mul_iff_mul_eq.mp (mul_inv_eq_iff_eq_mul.mp ek))
    simp only [map_mul,map_pow] at eqG
    apply witness_bad_inv k.val
    rw [fourth_pow]
    exact eqG

/-- Negative answer to Kourovka 20.4(b). -/
theorem kourovka_20_4b :
    ∃ (H : Type) (_ : Group H) (_ : Finite H),
      IsCut H ∧ ∃ Q : Sylow 3 H, ¬ IsCut Q :=
  ⟨G, inferInstance, inferInstance, ambient_cut, P, rotations_not_cut⟩

end Cut

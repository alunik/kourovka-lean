import K1745.Base

namespace K1745

local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem finite_G : Finite G :=
  Finite.of_injective (fun e : G => (e : V → V)) (by
    intro x y h
    exact LinearEquiv.ext (fun v => congrFun h v))

theorem card_G :
    Nat.card G = 10047034039678647927722437596719882325974283386880 := by
  let e := (Matrix.GeneralLinearGroup.toLin (n := Fin 6) (R := F)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F V)
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field (𝔽 := F) 6, ZMod.card]
  norm_num [Fin.prod_univ_succ]

theorem hall_of_card (J : Subgroup G) (hj : Nat.card J = 5 * 11 ^ 6) :
    Nat.Coprime (Nat.card J) J.index := by
  have h := J.card_mul_index
  rw [card_G, hj] at h
  have e : J.index = 1134257757952297203169683414426021156028416 := by
    norm_num at h
    omega
  rw [hj,e]
  decide

end K1745

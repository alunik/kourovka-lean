import Cut.Defs

/-! The nonsymmetric central extension, its rotation and sign actions, and
the group laws on the base and on the whole semidirect product. -/

namespace Cut
set_option autoImplicit false

private def baseInverse (v : N) : N :=
  ⟨-v.a, -v.d + v.a * S v.b + dot v.x v.m, -v.b, -v.t, -v.x, -v.m,
    -v.z + (diag v.a + v.t) * v.m + v.x * v.b, by
      have h : S (-v.t) + S v.t = 0 := by
        rw [← S_add, neg_add_cancel]
        simp [S]
      simpa [v.ht] using h⟩

-- The polynomial giving the carry is a cocycle. All other correction
-- terms are bilinear on the quotient by the two central coordinates.
instance : Group N where
  mul := mulN
  one := oneN
  inv := baseInverse
  mul_assoc u v w := by
    change mulN (mulN u v) w = mulN u (mulN v w)
    apply N.ext
    · exact add_assoc _ _ _
    · simp only [mulN, carry, dot, S, Pi.add_apply, Pi.mul_apply]
      ring
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · funext i
      simp [mulN, diag]
      ring
  one_mul v := by
    change mulN oneN v = v
    have hz : diag 0 = 0 := rfl
    apply N.ext <;> simp [mulN, oneN, carry, dot, S, hz]
  mul_one v := by
    change mulN v oneN = v
    apply N.ext <;> simp [mulN, oneN, carry, dot, S]
  inv_mul_cancel v := by
    change mulN (baseInverse v) v = oneN
    apply N.ext <;> simp [mulN, oneN, baseInverse, carry, dot, S]
    · ring
    · funext i
      simp [diag]
      ring

private theorem grRadd (v w : E) : R (v + w) = R v + R w := by
  funext i
  fin_cases i <;> rfl

private theorem grRmul (v w : E) : R (v * w) = R v * R w := by
  funext i
  fin_cases i <;> rfl

private theorem grRdiag (a : K) : R (diag a) = diag a := by
  funext i
  fin_cases i <;> rfl

private theorem grRdot (v w : E) : dot (R v) (R w) = dot v w := by
  rw [dot, ← grRmul, S_R, dot]

private theorem grR3 (v : E) : R (R (R v)) = v := by
  funext i
  fin_cases i <;> rfl

private theorem grRho3 (v : N) : rho (rho (rho v)) = v := by
  apply N.ext <;> simp only [rho, grR3]
  change v.d + v.a + v.t 0 + v.a + v.t 2 + v.a + v.t 1 = v.d
  have ha : v.a + v.a + v.a = 0 := S_diag v.a
  have ht : v.t 0 + v.t 1 + v.t 2 = 0 := v.ht
  linear_combination ha + ht

private theorem grRhoMul (u v : N) : rho (u * v) = rho u * rho v := by
  change rho (mulN u v) = mulN (rho u) (rho v)
  apply N.ext <;> simp only [rho, mulN, grRadd, grRmul, grRdiag, S_R, grRdot,
    Pi.add_apply]
  ring

private theorem grEpsMul (s t : Sign) : eps (smulS s t) = eps s * eps t := by
  funext i
  cases s <;> cases t <;> fin_cases i <;> simp [smulS, eps, vec]

private theorem grEpsRot (s : Sign) : R (eps s) = eps (cyc s) := by
  funext i
  cases s <;> fin_cases i <;> rfl

private theorem grSsquare : ∀ s : Sign, smulS s s = .o := by decide

private theorem grSignDot (s : Sign) (u v : E) :
    dot (eps s * u) (eps s * v) = dot u v := by
  have h : eps s * u * (eps s * v) = eps s * eps s * (u * v) := by ring
  rw [dot, h, ← grEpsMul, grSsquare, eps, one_mul, dot]

private theorem grSignMul (s : Sign) (u v : N) :
    sign s (u * v) = sign s u * sign s v := by
  change sign s (mulN u v) = mulN (sign s u) (sign s v)
  apply N.ext <;> simp only [sign, mulN, grSignDot] <;> ring

private theorem grRotMul (r : Rot) (u v : N) :
    rot r (u * v) = rot r u * rot r v := by
  cases r <;> simp [rot, grRhoMul]

theorem act_o_o (n : N) : act .o .o n = n := by
  apply N.ext <;> simp [act, sign, rot, eps]

theorem act_mul (s : Sign) (r : Rot) (u v : N) :
    act s r (u * v) = act s r u * act s r v := by
  unfold act
  rw [grRotMul, grSignMul]

private theorem grActOne (s : Sign) (r : Rot) : act s r 1 = 1 := by
  have h := (act_mul s r 1 1).symm
  rw [one_mul] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

private theorem grSignComp (s t : Sign) (v : N) :
    sign s (sign t v) = sign (smulS s t) v := by
  apply N.ext <;> simp [sign, grEpsMul, mul_assoc]

private theorem grRhoSign (s : Sign) (v : N) :
    rho (sign s v) = sign (cyc s) (rho v) := by
  apply N.ext <;> simp only [rho, sign, grRmul, grEpsRot]

private theorem grRotSign (r : Rot) (s : Sign) (v : N) :
    rot r (sign s v) = sign (twist r s) (rot r v) := by
  cases r <;> simp [rot, twist, grRhoSign]

private theorem grRotComp (r r' : Rot) (v : N) :
    rot r (rot r' v) = rot (rmulR r r') v := by
  cases r <;> cases r' <;> simp [rmulR, rot, grRho3]

private theorem grActComp (s : Sign) (r : Rot) (t : Sign) (r' : Rot) (v : N) :
    act s r (act t r' v) = act (smulS s (twist r t)) (rmulR r r') v := by
  unfold act
  rw [grRotSign, grRotComp, grSignComp]

private def grBack : Rot → Rot
  | .o => .o
  | .p => .q
  | .q => .p

private def wholeInverse (g : G) : G :=
  let r := grBack g.r
  let s := twist r g.s
  ⟨act s r g.n⁻¹, s, r⟩

private theorem grSassoc : ∀ s t u : Sign,
    smulS (smulS s t) u = smulS s (smulS t u) := by decide

private theorem grRassoc : ∀ r r' t : Rot,
    rmulR (rmulR r r') t = rmulR r (rmulR r' t) := by decide

private theorem grTwistMul : ∀ (r : Rot) (s t : Sign),
    twist r (smulS s t) = smulS (twist r s) (twist r t) := by decide

private theorem grTwistComp : ∀ (r r' : Rot) (s : Sign),
    twist (rmulR r r') s = twist r (twist r' s) := by decide

instance : Group G where
  mul := mulG
  one := ⟨1,.o,.o⟩
  inv := wholeInverse
  mul_assoc u v w := by
    change mulG (mulG u v) w = mulG u (mulG v w)
    apply G.ext
    · simp only [mulG, mul_assoc, act_mul, grActComp]
    · simp only [mulG, grTwistMul, grTwistComp, grSassoc]
    · exact grRassoc _ _ _
  one_mul v := by
    change mulG ⟨1,.o,.o⟩ v = v
    apply G.ext <;> simp [mulG, act_o_o, smulS, twist, rmulR]
  mul_one v := by
    change mulG v ⟨1,.o,.o⟩ = v
    have hs : ∀ s : Sign, smulS s .o = s := by decide
    have hr : ∀ r : Rot, rmulR r .o = r := by decide
    have ht : ∀ r : Rot, twist r .o = .o := by decide
    apply G.ext <;> simp [mulG, grActOne, hs, ht, hr]
  inv_mul_cancel v := by
    change mulG (wholeInverse v) v = ⟨1,.o,.o⟩
    have hr : ∀ r : Rot, rmulR (grBack r) r = .o := by decide
    apply G.ext <;> simp only [mulG, wholeInverse, ← act_mul, inv_mul_cancel,
      grActOne, grSsquare, hr]

end Cut

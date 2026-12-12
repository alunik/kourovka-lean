import Cut.Defs

namespace Cut

private theorem baseTriple (x : K) : x+x+x=0 := by revert x; decide

private theorem baseETriple (x : E) : x+x+x=0 := by
  funext i
  exact baseTriple (x i)

private theorem baseAct (n : N) : act .o .o n = n := by
  simp [act, sign, rot, eps]

private theorem baseDotAdd (x y z : E) : dot (x+y) z = dot x z + dot y z := by
  unfold dot
  rw [add_mul, S_add]

private theorem baseCubeD (a d p q : K) :
    d+d+carry a a+a*p+q+d+carry (a+a) a+(a+a)*p+(q+q)=a := by
  have h : carry a a + carry (a+a) a = a := by revert a; decide
  linear_combination baseTriple d + baseTriple (a*p) + baseTriple q + h

private theorem baseCubeZ (a z t m x b : K) :
    z+z+(a+t)*m+x*b+z+(a+a+(t+t))*m+(x+x)*b=0 := by
  linear_combination baseTriple z + baseTriple ((a+t)*m) + baseTriple (x*b)

private def baseShift (n : N) : N := { n with d := n.d + n.a }

private def baseCent (a : K) : N := ⟨0,a,0,0,0,0,0,by simp [S]⟩

private theorem baseCube (n : N) : n*n*n = baseCent n.a := by
  change mulN (mulN n n) n = _
  apply N.ext
  · exact baseTriple n.a
  · simp only [mulN,baseCent,baseDotAdd]
    exact baseCubeD n.a n.d (S n.b) (dot n.x n.m)
  · exact baseETriple n.b
  · exact baseETriple n.t
  · exact baseETriple n.x
  · exact baseETriple n.m
  · funext i
    exact baseCubeZ n.a (n.z i) (n.t i) (n.m i) (n.x i) (n.b i)

private theorem baseIncMul (n m : N) : inc n * inc m = inc (n*m) := by
  change inc (n * act .o .o m) = _
  rw [baseAct]

private theorem baseFourth (n : N) : fourth (inc n) = inc (baseShift n) := by
  unfold fourth
  rw [baseIncMul,baseIncMul,baseIncMul,baseCube]
  change inc (mulN (baseCent n.a) n) = _
  have hz : diag 0 = 0 := rfl
  simp [mulN, baseCent, baseShift, hz, carry, dot, S, add_comm]

private def baseConj (B T X M : E) (ht : S T = 0) : N := ⟨0,0,B,T,X,M,0,ht⟩

private theorem baseWitness (n : N) (s : Sign) (r : Rot)
    (B T X M : E) (ht : S T = 0)
    (ha : (act s r n).a = n.a) (hb : (act s r n).b = n.b)
    (htt : (act s r n).t = n.t) (hx : (act s r n).x = n.x)
    (hm : (act s r n).m = n.m)
    (hd : (act s r n).d + dot X n.m = n.d + n.a + n.a*S B + dot n.x M)
    (hz : (act s r n).z + T*n.m + X*n.b =
      n.z + (diag n.a+n.t)*M + n.x*B) :
    ∃ h : G, h * inc n = fourth (inc n) * h := by
  refine ⟨⟨baseConj B T X M ht,s,r⟩, ?_⟩
  rw [baseFourth]
  apply G.ext
  · change mulN (baseConj B T X M ht) (act s r n) =
      mulN (baseShift n) (act .o .o (baseConj B T X M ht))
    rw [baseAct]
    have h0 : diag 0 = 0 := rfl
    apply N.ext <;>
      simp only [mulN,baseShift,baseConj,ha,hb,htt,hx,hm,h0,carry,
        add_zero,zero_add,zero_mul,mul_zero,neg_zero]
    · exact hd
    · exact add_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _
    · exact hz
  · change smulS s (twist r .o) = smulS .o (twist .o s)
    cases r <;> cases s <;> rfl
  · change rmulR r .o = rmulR .o r
    cases r <;> rfl

private theorem baseSimple (n : N) (B T X M : E) (ht : S T = 0)
    (hd : dot X n.m - n.a*S B - dot n.x M = n.a)
    (hz : T*n.m + X*n.b = (diag n.a+n.t)*M + n.x*B) :
    ∃ h : G, h * inc n = fourth (inc n) * h := by
  refine baseWitness n .o .o B T X M ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [baseAct]
  · linear_combination hd
  · rw [add_assoc, hz, ←add_assoc]

private theorem baseSDiag (c : K) (x : E) : S (diag c * x) = c * S x := by
  simp [diag,S]
  ring

private theorem baseSSub (x y : E) : S (x-y) = S x - S y := by
  simp [S]
  ring

private theorem baseRel (n : N)
    (hn : ¬∃ h : G, h * inc n = fourth (inc n) * h)
    (B T X M : E) (ht : S T = 0)
    (hz : T*n.m + X*n.b = (diag n.a+n.t)*M + n.x*B) :
    dot X n.m - n.a*S B - dot n.x M = 0 := by
  by_contra h
  let c := n.a / (dot X n.m - n.a*S B - dot n.x M)
  apply hn
  refine baseSimple n (diag c*B) (diag c*T) (diag c*X) (diag c*M) ?_ ?_ ?_
  · rw [baseSDiag,ht,mul_zero]
  · unfold dot
    rw [mul_assoc (diag c) X, baseSDiag, baseSDiag,
      mul_left_comm n.x (diag c) M, baseSDiag]
    unfold dot at h
    have hc : c * (S (X*n.m) - n.a*S B - S (n.x*M)) = n.a := div_mul_cancel₀ _ h
    linear_combination hc
  · rw [mul_assoc (diag c) T, mul_assoc (diag c) X, ←mul_add, hz]
    ring

private def baseSpike (i : Fin 3) (u : K) : E := fun j => if i = j then u else 0

private theorem baseSpikeS (i : Fin 3) (u : K) : S (baseSpike i u) = u := by
  fin_cases i <;> simp [S,baseSpike]

private theorem baseSpikeRight (i : Fin 3) (u : K) (x : E) :
    x * baseSpike i u = baseSpike i (x i * u) := by
  funext j
  by_cases h : i = j
  · subst j
    simp [baseSpike]
  · simp [baseSpike,h]

private theorem baseSpikeLeft (i : Fin 3) (u : K) (x : E) :
    baseSpike i u * x = baseSpike i (x i * u) := by
  rw [mul_comm,baseSpikeRight]

private theorem baseSquare (a : K) (h : a ≠ 0) : a*a = 1 := by
  revert a
  decide

private theorem baseAllX (n : N)
    (hn : ¬∃ h : G, h * inc n = fourth (inc n) * h) (i : Fin 3) :
    n.x i ≠ 0 := by
  intro h
  apply hn
  refine baseSimple n (baseSpike i (-1)) 0 0 0 (by simp [S]) ?_ ?_
  · simp [dot,baseSpikeS,show S 0=0 by simp [S]]
  · simp [baseSpikeRight,h,show baseSpike i 0 = 0 by funext j; simp [baseSpike]]

private theorem baseAllT (n : N)
    (hn : ¬∃ h : G, h * inc n = fourth (inc n) * h) (ha : n.a ≠ 0) :
    n.t = 0 := by
  funext i
  have hx := baseAllX n hn i
  have e := baseRel n hn (baseSpike i (-(n.x i) * (n.a+n.t i))) 0 0
    (baseSpike i 1) (by simp [S]) (by
      rw [zero_mul,zero_mul,zero_add,baseSpikeRight,baseSpikeRight]
      have ex : n.x i * (-(n.x i) * (n.a+n.t i)) = -(n.a+n.t i) := by
        rw [←mul_assoc,mul_neg,baseSquare _ hx]
        ring
      rw [ex,Pi.add_apply,mul_one]
      change 0 = baseSpike i (n.a+n.t i) + baseSpike i (-(n.a+n.t i))
      funext j
      by_cases h : i = j <;> simp [baseSpike,h])
  simp only [dot,zero_mul,baseSpikeRight,baseSpikeS,mul_one,show S 0=0 by simp [S]] at e
  have eq : n.a*n.x i*n.t i = 0 := by
    linear_combination e - n.x i * baseSquare _ ha
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero ha hx)

private theorem baseAllM (n : N)
    (hn : ¬∃ h : G, h * inc n = fourth (inc n) * h) :
    n.m = diag n.a*n.x*n.b := by
  funext i
  have hx := baseAllX n hn i
  have e := baseRel n hn (baseSpike i (n.x i*n.b i)) 0 (baseSpike i 1)
    0 (by simp [S]) (by
      rw [zero_mul,zero_add,mul_zero,zero_add,baseSpikeRight,baseSpikeLeft,
        ←mul_assoc,baseSquare _ hx,one_mul,mul_one])
  simp only [dot,mul_zero,baseSpikeLeft,baseSpikeS,mul_one,show S 0=0 by simp [S]] at e
  change n.m i = n.a * n.x i * n.b i
  linear_combination e

private theorem baseAllB (n : N)
    (hn : ¬∃ h : G, h * inc n = fourth (inc n) * h) (ha : n.a ≠ 0) :
    n.b = diag (n.b 0) := by
  funext i
  let T := baseSpike i 1 - baseSpike 0 1
  have e := baseRel n hn (T*(diag n.a*n.b)) T 0 0
    (by unfold T; rw [baseSSub,baseSpikeS,baseSpikeS,sub_self]) (by
      rw [baseAllM n hn]
      ring)
  unfold T at e
  simp only [dot,mul_zero,zero_mul,show S 0=0 by simp [S],
    sub_mul,baseSSub,baseSpikeLeft,baseSpikeS,mul_one,Pi.mul_apply,diag] at e
  change n.b i = n.b 0
  linear_combination -e - (n.b i - n.b 0) * baseSquare _ ha

private theorem baseSigns3 (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (c = a ∧ a = b ∧ b = c) ∨
    (c = a ∧ -a = b ∧ -b = c) ∨
    (-c = a ∧ a = b ∧ -b = c) ∨
    (-c = a ∧ -a = b ∧ b = c) := by
  have pair (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) : x = y ∨ -x = y := by
    by_cases h : x = y
    · exact Or.inl h
    have h0 : (x-y)*(x+y)=0 := by linear_combination baseSquare _ hx - baseSquare _ hy
    have h1 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h)
    right
    linear_combination -h1
  rcases pair c a hc ha with h1 | h1 <;> rcases pair a b ha hb with h2 | h2
  · exact Or.inl ⟨h1,h2,by rw [←h2,←h1]⟩
  · exact Or.inr (Or.inl ⟨h1,h2,by rw [←h2,←h1,neg_neg]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1,h2,by rw [←h2,←h1,neg_neg]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1,h2,by rw [←h2,←h1,neg_neg]⟩))

private theorem baseSigns (x : E) (hx : ∀ i, x i ≠ 0) :
    ∃ s : Sign, eps s * R x = x := by
  rcases baseSigns3 _ _ _ (hx 0) (hx 1) (hx 2) with
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · refine ⟨.o, ?_⟩
    funext i
    fin_cases i <;> simp [eps,R,vec] <;> assumption
  · refine ⟨.i, ?_⟩
    funext i
    fin_cases i <;> simp [eps,R,vec] <;> assumption
  · refine ⟨.j, ?_⟩
    funext i
    fin_cases i <;> simp [eps,R,vec] <;> assumption
  · refine ⟨.k, ?_⟩
    funext i
    fin_cases i <;> simp [eps,R,vec] <;> assumption

private theorem baseRMul (x y : E) : R (x*y) = R x * R y := by
  funext i
  fin_cases i <;> rfl

private theorem baseRDiag (a : K) : R (diag a) = diag a := by
  funext i
  fin_cases i <;> rfl

private theorem baseEpsSq (s : Sign) : eps s * eps s = 1 := by
  funext i
  cases s <;> fin_cases i <;> simp [eps,vec]

private theorem baseExceptional (n : N)
    (hx : ∀ i, n.x i ≠ 0) (ht : n.t = 0)
    (hm : n.m = diag n.a*n.x*n.b) (hb : n.b = diag (n.b 0)) :
    ∃ h : G, h * inc n = fourth (inc n) * h := by
  obtain ⟨s,hs⟩ := baseSigns n.x hx
  have he : n.x * eps s = R n.x := by
    calc
      n.x * eps s = eps s * (eps s * R n.x) := by rw [hs,mul_comm]
      _ = R n.x := by rw [←mul_assoc,baseEpsSq,one_mul]
  have hxx : n.x * n.x = 1 := by
    funext i
    exact baseSquare _ (hx i)
  let B := n.x * (eps s * R n.z - n.z)
  have hB : S B = 0 := by
    unfold B
    rw [mul_sub,baseSSub,←mul_assoc,he,←baseRMul,S_R,sub_self]
  have hbm : R n.b = n.b := by rw [hb,baseRDiag]
  have htm : R n.t = n.t := by
    rw [ht]
    exact baseRDiag 0
  have hmm : eps s * R n.m = n.m := by
    rw [hm,baseRMul,baseRMul,baseRDiag,hbm,←mul_assoc,mul_left_comm,hs]
  refine baseWitness n s .p B 0 0 0 (by simp [S]) rfl hbm htm hs hmm ?_ ?_
  · change n.d+n.a+n.t 0+dot 0 n.m = n.d+n.a+n.a*S B+dot n.x 0
    rw [hB]
    simp [ht,dot,S]
  · change eps s*R n.z+0*n.m+0*n.b = n.z+(diag n.a+n.t)*0+n.x*B
    unfold B
    rw [←mul_assoc n.x, hxx]
    simp

theorem base (n : N) : ∃ h : G, h * inc n = fourth (inc n) * h := by
  by_cases ha : n.a = 0
  · refine baseSimple n 0 0 0 0 (by simp [S]) ?_ ?_ <;> simp [ha,dot,S]
  by_contra hn
  exact hn (baseExceptional n (baseAllX n hn) (baseAllT n hn ha)
    (baseAllM n hn) (baseAllB n hn ha))

end Cut

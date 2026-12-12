import Cut.Defs

namespace Cut
namespace Mixed

private theorem triple (a : K) : a + a + a = 0 := by
  revert a
  decide

private theorem s_sub (u v : E) : S (u-v) = S u - S v := by
  simp [S]
  ring

private theorem d_add (p q : K) : diag p + diag q = diag (p+q) := rfl

private theorem r_add (u v : E) : R (u+v) = R u + R v := by
  funext i
  fin_cases i <;> simp [R,vec]

private theorem r_const (p : K) : R (diag p) = diag p := by
  funext i
  fin_cases i <;> simp [R,diag,vec]

private theorem r_zero : R 0 = 0 := by
  funext i
  fin_cases i <;> simp [R,vec]

private theorem norm_eq (v : E) : v + R v + R (R v) = diag (S v) := by
  funext i
  fin_cases i
  · change v 0 + v 2 + v 1 = v 0 + v 1 + v 2
    abel
  · change v 1 + v 0 + v 2 = v 0 + v 1 + v 2
    abel
  · change v 2 + v 1 + v 0 = v 0 + v 1 + v 2
    abel

private theorem diag_prod (p : K) (v : E) : S (diag p * v) = p * S v := by
  simp [S,diag]
  ring

private theorem prod_diag (v : E) (p : K) : S (v * diag p) = p * S v := by
  rw [mul_comm, diag_prod]

/-- A particular solution to the vector part of the mixed-coset equations. -/
private def delta (v : E) : E := vec 0 (S v) (-(S v))

private theorem s_delta (v : E) : S (delta v) = 0 := by
  simp [S,delta,vec]

private theorem delta_zero (v : E) (h : S v = 0) : delta v = 0 := by
  funext i
  fin_cases i <;> simp [delta,vec,h]

private theorem delta_eq (v : E) (p : K) :
    delta v + diag p + v = v + diag (S v) + R (delta v + diag p) := by
  rw [r_add,r_const]
  have h : delta v = diag (S v) + R (delta v) := by
    funext i
    fin_cases i <;> simp [delta,vec,diag,R]
    rw [neg_eq_iff_add_eq_zero, ← add_assoc, triple]
  conv => lhs; rw [h]
  abel

private theorem solve_vec (q : E) (hq : S q = 0) : ∃ z : E, z + q = R z := by
  refine ⟨vec 0 (-(q 1)) (q 0), ?_⟩
  funext i
  fin_cases i <;> simp [R,vec]
  unfold S at hq
  linear_combination hq

private theorem solve_scalars (B M X r s : K)
    (h : B = 0 → M = 0 → X = 0 → s = 0) :
    ∃ p q u v : K, r + p*B - q + u*M = 0 ∧ s + q*M + u*B - v*X = 0 := by
  by_cases hb : B = 0
  · by_cases hm : M = 0
    · by_cases hx : X = 0
      · exact ⟨0,r,0,0,by simp [h hb hm hx,hm]⟩
      · exact ⟨0,r,0,s/X,by simp [hm,div_mul_cancel₀ _ hx]⟩
    · refine ⟨0,(-s)/M,((-s)/M-r)/M,0,?_⟩
      simp only [hb,div_mul_cancel₀ _ hm]
      constructor <;> ring
  · refine ⟨(-(r+(-s/B)*M))/B,0,-s/B,0,?_⟩
    simp only [div_mul_cancel₀ _ hb]
    constructor <;> ring

private def n4 (n : N) : N := n * rho n * rho (rho n) * n

private theorem n4_a (n : N) : (n4 n).a = n.a := by
  change n.a + n.a + n.a + n.a = n.a
  rw [triple, zero_add]

private theorem n4_t (n : N) : (n4 n).t = n.t := by
  change n.t + R n.t + R (R n.t) + n.t = n.t
  rw [norm_eq,n.ht]
  have dz : diag 0 = 0 := rfl
  rw [dz,zero_add]

private theorem n4_b (n : N) : (n4 n).b = n.b + diag (S n.b) := by
  change n.b + R n.b + R (R n.b) + n.b = _
  rw [norm_eq,add_comm]

private theorem n4_x (n : N) : (n4 n).x = n.x + diag (S n.x) := by
  change n.x + R n.x + R (R n.x) + n.x = _
  rw [norm_eq,add_comm]

private theorem n4_m (n : N) : (n4 n).m = n.m + diag (S n.m) := by
  change n.m + R n.m + R (R n.m) + n.m = _
  rw [norm_eq,add_comm]

private theorem no_sign (n : N) : sign .o n = n := by
  simp [sign,eps]

private theorem gprod (v w : G) : v*w = mulG v w := rfl

private theorem reduce (n h : N) (hh : h*n = n4 n * rho h) :
    inc h * liftR n = fourth (liftR n) * inc h := by
  unfold n4 at hh
  simp only [fourth,gprod,mulG,inc,liftR,act,twist,cyc,smulS,rmulR,no_sign,
    rot,Function.comp_apply,id_eq, hh]

private theorem nprod (v w : N) : v*w = mulN v w := rfl

private theorem shift_const (v : E) (h : S v = 0) :
    R v = v + diag (v 2 - v 0) := by
  unfold S at h
  funext i
  fin_cases i
  · change v 2 = v 0 + (v 2 - v 0)
    ring
  · change v 0 = v 1 + (v 2 - v 0)
    linear_combination triple (v 0) - h
  · change v 1 = v 2 + (v 2 - v 0)
    linear_combination h - triple (v 2)

private theorem dot_rot_l (u v : E) (hu : S u = 0) (hv : S v = 0) :
    S (R u * v) = S (u * v) := by
  rw [shift_const u hu,add_mul,S_add,diag_prod,hv,mul_zero,add_zero]

private theorem dot_rot_r (u v : E) (hu : S u = 0) (hv : S v = 0) :
    S (u * R v) = S (u * v) := by
  rw [shift_const v hv,mul_add,S_add,prod_diag,hu,mul_zero,add_zero]

private theorem n4_z (n : N) (hb : S n.b = 0) (hm : S n.m = 0) (hx : S n.x = 0) :
    S (n4 n).z = S n.z := by
  have ht := n.ht
  simp only [n4,nprod,mulN,rho,add_mul,S_add,S_R,diag_prod,hm,hb,hx,ht,
    dot_rot_l,dot_rot_r,mul_zero,zero_add,add_zero]
  linear_combination triple (S n.z) + 2 * triple (S (n.t*n.m)) + 2 * triple (S (n.x*n.b))

private def dr (n : N) : K :=
  n.d + dot (delta n.x) n.m - (n4 n).d -
    dot (n.x + diag (S n.x)) (R (delta n.m))

private def dz (n : N) (q u v : K) : E :=
  (n.z + diag q*n.m + (delta n.x + diag u)*n.b) -
    ((n4 n).z + (diag n.a + n.t)*R (delta n.m) +
      (n.x + diag (S n.x))*R (delta n.b + diag v))

private def sz (n : N) : K := S (dz n 0 0 0)

private theorem sz_zero (n : N) (hb : S n.b = 0) (hm : S n.m = 0) (hx : S n.x = 0) :
    sz n = 0 := by
  have hz : diag 0 = 0 := rfl
  simp only [sz,dz,delta_zero n.b hb,delta_zero n.x hx,delta_zero n.m hm,hz,
    zero_mul,add_zero,r_zero,mul_zero,s_sub,n4_z n hb hm hx,sub_self]

private theorem dz_sum (n : N) (q u v : K) :
    S (dz n q u v) = sz n + q*S n.m + u*S n.b - v*S n.x := by
  simp only [sz,dz,r_add,r_const,mul_add,add_mul,s_sub,S_add,diag_prod,prod_diag,S_diag]
  ring

private def conjN (n : N) (p q u v : K) (z : E) : N :=
  ⟨p,0,delta n.b + diag v,diag (q-p),delta n.x + diag u,delta n.m,z,S_diag _⟩

private theorem finish (n : N) (p q u v : K) (z : E)
    (hd : dr n + p*S n.b - q + u*S n.m = 0)
    (hz : z + dz n q u v = R z) :
    conjN n p q u v z * n = n4 n * rho (conjN n p q u v z) := by
  apply N.ext
  · change p + n.a = (n4 n).a + p
    rw [n4_a,add_comm]
  · simp only [nprod,mulN,rho,conjN,n4_a,n4_x,S_R,S_add,s_delta,S_diag,dot,add_mul,diag_prod]
    simp only [dr,dot,add_mul,S_add,diag_prod,S_R,s_delta] at hd
    change 0 + n.d + carry p n.a + p*S n.b + (S (delta n.x*n.m) + u*S n.m) =
      (n4 n).d + (0 + p + (q-p)) + carry n.a p + n.a*(0+0) +
      (S (n.x*R (delta n.m)) + S n.x*0)
    unfold carry
    linear_combination hd
  · change delta n.b + diag v + n.b = (n4 n).b + R (delta n.b + diag v)
    rw [n4_b,delta_eq]
  · change diag (q-p) + n.t = (n4 n).t + R (diag (q-p))
    rw [n4_t,r_const,add_comm]
  · change delta n.x + diag u + n.x = (n4 n).x + R (delta n.x + diag u)
    rw [n4_x,delta_eq]
  · change delta n.m + n.m = (n4 n).m + R (delta n.m)
    rw [n4_m]
    have h := delta_eq n.m 0
    have hz0 : diag 0 = 0 := rfl
    simpa only [hz0,add_zero] using h
  · simp only [nprod,mulN,conjN,rho,n4_a,n4_t,n4_x,d_add,add_sub_cancel]
    unfold dz at hz
    linear_combination hz

end Mixed

theorem mixed (n : N) : ∃ h : N, inc h * liftR n = fourth (liftR n) * inc h := by
  obtain ⟨p,q,u,v,hd,hs⟩ := Mixed.solve_scalars (S n.b) (S n.m) (S n.x)
    (Mixed.dr n) (Mixed.sz n) (Mixed.sz_zero n)
  rw [← Mixed.dz_sum] at hs
  obtain ⟨z,hz⟩ := Mixed.solve_vec _ hs
  exact ⟨_, Mixed.reduce n _ (Mixed.finish n p q u v z hd hz)⟩

/-- With associativity and the base cube formula, the rotation coset has exponent
dividing nine. The expression uses only the multiplication from the definitions. -/
theorem mixedOrder (assoc : ∀ x y z : G, (x*y)*z = x*(y*z))
    (cube : ∀ n : N, n.a=0 → n*n*n = 1) (n : N) :
    let a := fourth (liftR n); a * a * liftR n = 1 := by
  let g := liftR n
  let k := n * rho n * rho (rho n)
  have hg : g*g*g = inc k := by
    simp only [g,k,Mixed.gprod,mulG,inc,liftR,act,twist,cyc,smulS,rmulR,
      Mixed.no_sign,rot,Function.comp_apply]
  have hk : k.a = 0 := Mixed.triple n.a
  have hkc : inc k * inc k * inc k = inc (k*k*k) := by
    simp only [Mixed.gprod,mulG,inc,act,twist,smulS,rmulR,Mixed.no_sign,rot,id_eq]
  change fourth g * fourth g * g = 1
  calc
    _ = (g*g*g)*(g*g*g)*(g*g*g) := by simp only [fourth,assoc]
    _ = 1 := by rw [hg,hkc,cube k hk]; rfl

#print axioms mixed
#print axioms mixedOrder

end Cut

import Cut.Defs
namespace Cut

def baseEquiv : N ≃ K × K × E × K × K × E × E × E where
  toFun n := (n.a,n.d,n.b,n.t 0,n.t 1,n.x,n.m,n.z)
  invFun
    | (a,d,b,t,u,x,m,z) =>
      ⟨a,d,b,vec t u (-(t+u)),x,m,z,by simp [S,vec]⟩
  left_inv n := by
    have h := n.ht
    simp only [S] at h
    apply N.ext
    all_goals try rfl
    funext i
    fin_cases i <;> simp [vec]; grind
  right_inv p := by rcases p with ⟨a,d,b,t,u,x,m,z⟩; rfl

def wholeEquiv : G ≃ N × Sign × Rot where
  toFun g := (g.n,g.s,g.r)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite N := Finite.of_equiv _ baseEquiv.symm
instance : Finite G := Finite.of_equiv _ wholeEquiv.symm

theorem cardN : Nat.card N = 3 ^ 16 := by
  rw [Nat.card_congr baseEquiv]
  simp only [Nat.card_prod, E, K, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rfl

theorem cardRot : Nat.card Rot = 3 := by rw [Nat.card_eq_fintype_card]; decide

theorem cardG : Nat.card G = 4 * 3 ^ 17 := by
  have hs : Nat.card Sign = 4 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_congr wholeEquiv, Nat.card_prod, Nat.card_prod, cardN, hs, cardRot]
  rfl

private theorem mnRaw (v w : N) : v*w = mulN v w := rfl
private theorem mgRaw (v w : G) : v*w = mulG v w := rfl

theorem cube_zero (n : N) (ha : n.a = 0) : n*n*n = 1 := by
  change n*n*n = oneN
  apply N.ext
  · simp [mnRaw,mulN,ha,oneN]
  · simp [mnRaw,mulN,ha,oneN,carry,dot,S]; grind
  all_goals
    funext i
    simp [mnRaw,mulN,ha,oneN,diag]; grind

def witness : G := inc ⟨1,0,0,0,vec 1 1 (-1),0,0,by simp [S]⟩

theorem witness_bad (h : G) (hs : h.s = .o) :
    h*witness ≠ fourth witness * h := by
  rintro e
  have hd := congrArg (fun g : G => g.n.d) e
  have hz (i : Fin 3) := congrArg (fun g : G => g.n.z i) e
  have hx (i : Fin 3) := congrArg (fun g : G => g.n.x i) e
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  have x0 := hx 0
  have x1 := hx 1
  have x2 := hx 2
  clear hz hx e
  cases hr : h.r
  · simp [witness,inc,fourth,mgRaw,mulG,mnRaw,mulN,act,hs,hr,rot,sign,eps,
      smulS,rmulR,twist,carry,diag,dot,S,vec] at hd z0 z1 z2
    grind
  all_goals
    simp [witness,inc,fourth,mgRaw,mulG,mnRaw,mulN,act,hs,hr,rot,sign,eps,
      smulS,rmulR,twist,rho,R,vec] at x0 x1 x2
    grind

theorem witness_bad_inv (h : G) : fourth witness * (h*witness) ≠ h := by
  intro e
  have ha := congrArg (fun g : G => g.n.a) e
  cases hr : h.r <;>
    simp [witness,inc,fourth,mgRaw,mulG,mnRaw,mulN,act,hr,rot,sign,rho,rmulR,smulS,twist] at ha <;> grind

end Cut

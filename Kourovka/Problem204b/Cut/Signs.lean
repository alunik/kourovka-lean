import Cut.Defs

namespace Cut

/-- The thirteenth power, with fixed bracketing before the group instance is available. -/
def thirteenth (g : G) : G :=
  let a := fourth g
  a * a * a * g

private theorem mulNN (v w : N) : v * w = mulN v w := rfl

private theorem signCube (n : N) :
    n * n * n = ⟨0,n.a,0,0,0,0,0,by simp [S]⟩ := by
  apply N.ext
  · change n.a + n.a + n.a = 0
    grind
  · simp [mulNN, mulN, dot, S, carry]
    have ha : n.a^3 = n.a := by generalize n.a = a; revert a; decide
    grind
  all_goals
    funext i
    simp [mulNN, mulN, diag]
    grind

private theorem mulSigns (n m : N) (s r : Sign) :
    (⟨n,s,.o⟩ : G) * ⟨m,r,.o⟩ = ⟨n * sign s m, smulS s r, .o⟩ := rfl

private theorem signZero (n : N) : sign .o n = n := by simp [sign, eps]

private theorem signSquare (s : Sign) : smulS s s = .o := by cases s <;> rfl

private theorem zeroMul (s : Sign) : smulS .o s = s := rfl

private theorem mulZero (s : Sign) : smulS s .o = s := by cases s <;> rfl

private def fourN (n : N) (s : Sign) := n * sign s n * n * sign s n

private theorem fourN_a (n : N) (s : Sign) : (fourN n s).a = n.a := by
  change n.a + n.a + n.a + n.a = n.a
  grind

private theorem fourthSign (n : N) (s : Sign) :
    fourth (⟨n,s,.o⟩ : G) = ⟨fourN n s,.o,.o⟩ := by
  simp [fourth, mulSigns, signSquare, signZero, fourN, zeroMul]

-- The fourth power lies in N and has the same first coordinate as n.
-- Its cube therefore changes only the central coordinate d by n.a.
private theorem thirteenthSign (n : N) (s : Sign) :
    thirteenth (⟨n,s,.o⟩ : G) =
      ⟨(⟨0,n.a,0,0,0,0,0,by simp [S]⟩ : N) * n,s,.o⟩ := by
  simp [thirteenth, fourthSign, mulSigns, signZero, zeroMul, signCube, fourN_a]

private theorem negSlot (s : Sign) (hs : s ≠ .o) :
    ∃ b : E, S b = -1 ∧ eps s * b = -b := by
  cases s with
  | o => contradiction
  | i => exact ⟨vec 0 (-1) 0, by decide, by decide⟩
  | j => exact ⟨vec (-1) 0 0, by decide, by decide⟩
  | k => exact ⟨vec (-1) 0 0, by decide, by decide⟩

/-- A single conjugator suffices. The sum of b gives the correction in d,
while the z-coordinate −x b cancels the extra term at the chosen negative slot. -/
theorem signCase (n : N) (s : Sign) (hs : s ≠ .o) :
    ∃ h : G, h * (⟨n,s,.o⟩ : G) = thirteenth (⟨n,s,.o⟩ : G) * h := by
  obtain ⟨b,hb,he⟩ := negSlot s hs
  refine ⟨inc ⟨0,0,b,0,0,0,-(n.x*b),by simp [S]⟩, ?_⟩
  rw [thirteenthSign]
  simp only [inc, mulSigns, signZero, mulZero, zeroMul]
  congr 1
  apply N.ext
  · simp [mulNN, mulN, sign]
  · simp [mulNN, mulN, sign, carry, dot, S]
    unfold S at hb
    grind
  · simp [mulNN, mulN, sign, add_comm]
  · simp [mulNN, mulN, sign]
  · simp [mulNN, mulN, sign]
  · simp [mulNN, mulN, sign]
  · funext i
    have hi := congrFun he i
    simp at hi
    simp [mulNN, mulN, sign, diag]
    grind

private theorem epsSq (s : Sign) (i : Fin 3) : eps s i * eps s i = 1 := by
  revert s i
  decide

set_option maxHeartbeats 2000000 in
/-- The ninth power squares to the identity, including for the trivial sign. -/
theorem signOrder (n : N) (s : Sign) :
    let g : G := ⟨n,s,.o⟩
    let a := fourth g
    (a * a * g) * (a * a * g) = 1 := by
  simp only [fourthSign, mulSigns, signZero, zeroMul, signSquare]
  apply G.ext
  · change _ = (oneN : N)
    apply N.ext
    · simp [mulNN, mulN, fourN, sign, oneN]
      grind
    · have h0 := epsSq s 0
      have h1 := epsSq s 1
      have h2 := epsSq s 2
      simp [mulNN, mulN, fourN, sign, oneN, S, dot, carry]
      grind
    all_goals
      funext i
      have hi := epsSq s i
      simp [mulNN, mulN, fourN, sign, oneN, diag]
      grind
  · rfl
  · rfl

end Cut

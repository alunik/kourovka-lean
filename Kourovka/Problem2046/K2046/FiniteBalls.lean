import K2046.Tree
/-! Finite separating actions of the colour-preserving group. -/
noncomputable section
namespace K2046
open Equiv

abbrev BallV (n : ℕ) := {v : V // v.1.length ≤ n}

instance (n : ℕ) : Finite (BallV n) := by
  letI : Finite {l : List C // l.length ≤ n} := List.finite_length_le C n
  exact Finite.of_injective (fun v : BallV n => (⟨v.val.val, v.2⟩ : {l : List C // l.length ≤ n}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : {l : List C // l.length ≤ n} => u.val) h)))

def flipBall (n : ℕ) (i : C) (x : BallV n) : BallV n :=
  if h : (step x.val i).1.length ≤ n then ⟨step x.val i, h⟩ else x

lemma flipBall_involutive (n : ℕ) (i : C) : Function.Involutive (flipBall n i) := by
  intro x
  by_cases h : (step x.val i).1.length ≤ n
  · apply Subtype.ext
    simp [flipBall,h,x.2]
  · simp [flipBall,h]

abbrev Q (n : ℕ) := Perm (BallV n)
def flipGen (n : ℕ) (i : C) : Q n :=
  ⟨flipBall n i, flipBall n i, flipBall_involutive n i, flipBall_involutive n i⟩

def readPath (n : ℕ) : V → Q n := walk 1 (fun p i => p * flipGen n i)

@[simp] lemma readPath_root (n : ℕ) : readPath n root = 1 := rfl

lemma readPath_step (n : ℕ) (x : V) (i : C) :
    readPath n (step x i) = readPath n x * flipGen n i := by
  refine walk_step (1 : Q n) (fun p i => p * flipGen n i) ?_ x i
  intro p j
  rw [mul_assoc]
  have h : flipGen n j * flipGen n j = 1 := Equiv.ext (flipBall_involutive n j)
  rw [h,mul_one]

lemma readPath_mul (n : ℕ) {g : L} (hg : g ∈ W) (x : V) :
    readPath n (g.1 x) = readPath n (g.1 root) * readPath n x := by
  refine reached (P := fun v => readPath n (g.1 v) =
    readPath n (g.1 root) * readPath n v) root (by simp) ?_ x
  intro y i ih
  rw [W_step hg, readPath_step, readPath_step, ih, mul_assoc]

def center (n : ℕ) : BallV n := ⟨root, Nat.zero_le _⟩

lemma readPath_recovers (n : ℕ) (x : V) (hx : x.1.length ≤ n) :
    ((readPath n x)⁻¹ (center n)).val = x := by
  refine root_induct (P := fun v => v.1.length ≤ n →
    ((readPath n v)⁻¹ (center n)).val = v) (fun _ => rfl) ?_ x hx
  intro v i hs ih hv
  have hv' := hv
  rw [hs, List.length_cons] at hv'
  have e := ih (Nat.le_of_succ_le hv')
  rw [readPath_step, mul_inv_rev, Equiv.Perm.mul_apply]
  change (flipBall n i ((readPath n v)⁻¹ (center n))).val = _
  unfold flipBall
  rw [dif_pos (by rw [e]; exact hv)]
  exact congrArg (fun z => step z i) e

lemma readPath_injOn (n : ℕ) : Set.InjOn (readPath n) {x : V | x.1.length ≤ n} := by
  intro x hx y hy h
  exact (readPath_recovers n x hx).symm.trans
    ((congrArg (fun p : Q n => (p⁻¹ (center n)).val) h).trans (readPath_recovers n y hy))

end K2046

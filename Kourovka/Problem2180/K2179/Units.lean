import K2179.UnitAction
import K2179.Letters

/-! The actual generator on the whole line, obtained from independently
chosen increasing maps in the unit intervals. -/
namespace K2179.Units
open K2179.Split K2179.Insert
open K2179.Charts (Line dyad)
open K2179.Letters (Letter)
noncomputable section

theorem zero (g : orderPerm) : toLine g 0 = 0 := by
  rw [← value_low, toLine_value]
  exact congrArg value (low_fixed (fromPerm_valid g) false)

theorem one (g : orderPerm) : toLine g 1 = 1 := by
  rw [← value_high, toLine_value]
  exact congrArg value (high_fixed (fromPerm_valid g) false)

abbrev Data := ℤ → orderPerm

def action (a : Data) (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + toLine (a ⌊x⌋) (x - (⌊x⌋ : ℝ))

theorem at_floor (a : Data) (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ action a x ∧ action a x < (⌊x⌋ : ℝ) + 1 := by
  let g := toLine (a ⌊x⌋)
  have h := g.monotone (sub_nonneg.mpr (Int.floor_le x))
  have k := g.strictMono (show x - (⌊x⌋ : ℝ) < 1 by linarith [Int.lt_floor_add_one x])
  unfold g at h k
  rw [zero] at h
  rw [one] at k
  unfold action
  exact ⟨le_add_of_nonneg_right h,add_lt_add_right k _⟩

theorem floor_action (a : Data) (x : ℝ) : ⌊action a x⌋ = ⌊x⌋ :=
  Int.floor_eq_iff.mpr (at_floor a x)

theorem comp (a b : Data) (x : ℝ) : action (a*b) x = action a (action b x) := by
  unfold action
  have e : ⌊(⌊x⌋ : ℝ) + toLine (b ⌊x⌋) (x - (⌊x⌋ : ℝ))⌋ = ⌊x⌋ := floor_action b x
  rw [e, Pi.mul_apply, map_mul, add_sub_cancel_left]
  rfl

theorem action_one (x : ℝ) : action 1 x = x := by
  rw [action,Pi.one_apply,map_one]
  exact add_sub_cancel _ _

theorem strict (a : Data) : StrictMono (action a) := by
  intro x y h
  rcases (Int.floor_mono h.le).eq_or_lt with e | lt
  · unfold action
    rw [e]
    exact add_lt_add_right ((toLine _).strictMono (sub_lt_sub_right h _)) _
  · have le : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt lt
    exact lt_of_lt_of_le (at_floor a x).2 (le.trans (at_floor a y).1)

def line : Data →* Line where
  toFun a :=
    StrictMono.orderIsoOfSurjective (action a) (strict a)
      (fun x => ⟨action a⁻¹ x,by rw [← comp,mul_inv_cancel,action_one]⟩)
  map_one' := DFunLike.ext _ _ (fun x => action_one x)
  map_mul' a b := DFunLike.ext _ _ (comp a b)

theorem at_unit (a : Data) (n : ℤ) {t : ℝ} (h : t ∈ unitInterval) :
    line a (n + t) = (n : ℝ) + toLine (a n) t := by
  change 0 ≤ t ∧ t ≤ 1 at h
  change action a _ = _
  rcases h.2.eq_or_lt with rfl | lt
  · have he : (n : ℝ) + 1 = ((n+1 : ℤ) : ℝ) := by push_cast; rfl
    rw [one, he, action, Int.floor_intCast, sub_self, zero, add_zero]
  · have he : ⌊(n : ℝ) + t⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [h.1],by linarith⟩
    rw [action, he, add_sub_cancel_left]

theorem exact_unit (a : Data) (n : ℤ) (x : X) :
    line a (n + value x) = (n : ℝ) + value ((a n).val x) := by
  rw [at_unit a n (t := value x) (project x).property,toLine_value]

theorem preserves (a : Data) (x : ℝ) : line a x ∈ dyad ↔ x ∈ dyad := by
  have hn : (⌊x⌋ : ℝ) ∈ dyad := by simp
  change action a x ∈ dyad ↔ _
  rw [action]
  constructor
  · intro h
    have ht := dyad.sub_mem h hn
    rw [add_sub_cancel_left,toLine_preserves] at ht
    simpa using dyad.add_mem ht hn
  · exact fun h => dyad.add_mem hn ((toLine_preserves _ _).mpr (dyad.sub_mem h hn))

theorem bounded (a : Data) (x : ℝ) : |line a x - x| ≤ 1 := by
  obtain ⟨l,h⟩ := at_floor a x
  change |action a x - x| ≤ 1
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

/-- True denotes increasing chart coordinates, false reversed coordinates. -/
def cell (n : ℤ) (b : Bool) (x : X) : ℝ :=
  (n : ℝ) + value (if b then x else mirror x)

def oriented (b : Bool) {f : Pair} (hf : Valid f) : orderPerm :=
  if b then asPerm hf else asPerm (reversePair_valid hf)

structure Stage (ι : Type) where
  tile : ℤ → ι
  pos : ℤ → Bool
  letter : ℤ → Letter

abbrev Parameter := {q : Pair // Valid q}
def empty : Parameter := ⟨blank,blank_valid⟩

variable {ι : Type}

def Stage.maps (G : Stage ι) (q : ι → Parameter) : Data :=
  fun n => oriented (G.pos n) ((G.letter n).ok.family.valid _ (q (G.tile n)).property)

def Stage.extra (G : Stage ι) (q : ι → Parameter) : Line := line (G.maps q)

theorem Stage.act (G : Stage ι) (q : ι → Parameter) (n : ℤ) (x : X) :
    G.extra q (cell n (G.pos n) x) =
      cell n (G.pos n) ((G.letter n).F (q (G.tile n)).val false x) := by
  unfold extra cell
  rw [exact_unit]
  unfold maps oriented
  cases G.pos n
  · change (n : ℝ) + value (mirror ((G.letter n).F _ false (mirror (mirror x)))) = _
    rw [mirror_mirror]
    rfl
  · rfl

/-- The distinguished occurrence gives the exact real equation needed in
each mounted operation, including both addresses of shared cutpoints. -/
theorem Stage.at_call (G : Stage ι) (q : ι → Parameter) (n : ℤ)
    (u v : Word) (call : ∀ f x, (G.letter n).F f false (put u x) = put v (f false x))
    (x : X) :
    G.extra q (cell n (G.pos n) (put u x)) =
      cell n (G.pos n) (put v ((q (G.tile n)).val false x)) := by
  rw [G.act,call]

#print axioms line
#print axioms preserves
#print axioms Stage.at_call
end
end K2179.Units

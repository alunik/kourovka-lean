import K516.Limit
import K516.Coproduct
import K516.Step
import K516.Block
import K516.Linear

noncomputable section
namespace K516

theorem xy_free : FreePair x y := by
  have e : (FreeGroup.lift (fun b : Bool => if b then y else x)) = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [x, y]
  unfold FreePair
  rw [e]
  exact Function.injective_id

abbrev T (L X : Type) [Group L] [Group X] := W (CP L X)
variable {L X Y : Type} [Group L] [Group X] [Group Y]

def inputA (p q : L) : T L F :=
  first (CP.left L F p) (CP.left L F q) (CP.right L F x) (CP.right L F y)
def inputB (p q : L) : T L F :=
  second (CP.left L F p) (CP.left L F q) (CP.right L F x) (CP.right L F y)

def entry (p q : L) : F →* T L F :=
  FreeGroup.lift fun b : Bool => if b then inputB p q else inputA p q

@[simp] theorem entry_x (p q : L) : entry p q x = inputA p q := by simp [x, entry]
@[simp] theorem entry_y (p q : L) : entry p q y = inputB p q := by simp [y, entry]

theorem entry_inj {p q : L} (hp : FreePair p q) : Function.Injective (entry p q) :=
  step_forward (CP.freeFour hp xy_free)

variable (L) in
def nest : X →* T L X := j.comp (CP.right L X)

variable (L) in
def promote (f : X →* Y) : T L X →* T L Y := W.map (CP.map L f)

theorem promote_nest (f : X →* Y) (z : X) :
    promote L f (nest L z) = nest L (f z) := by simp [promote, nest]

theorem promote_inj (f : X →* Y) (hf : Function.Injective f) :
    Function.Injective (promote L f) := W.map_injective _ (CP.map_injective L hf)

theorem countable_T [Countable L] [Countable X] : Countable (T L X) := by
  let f : T L X → (Fin 3 → CP L X) × Multiplicative (Fin 3) := fun g => (g.left, g.right)
  have hf : Function.Injective f := fun _ _ e =>
    SemidirectProduct.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact hf.countable

namespace Tower
variable (L) in
def stage : ℕ → GrpCat.{0}
  | 0 => GrpCat.of F
  | i+1 => GrpCat.of (T L (stage i))

variable (L) in
theorem countable [Countable L] (i : ℕ) : Countable (stage L i) := by
  induction i with
  | zero => exact inferInstanceAs (Countable F)
  | succ i ih => exact countable_T (L := L) (X := stage L i)

theorem linear [Countable L] (hL : ComplexLinear L) (hF : ComplexLinear F)
    (i : ℕ) : ComplexLinear (stage L i) := by
  induction i with
  | zero => exact hF
  | succ i ih =>
    let := countable L i
    exact (hL.cp ih).w

def push (e : F →* T L F) : ∀ i : ℕ, stage L i →* stage L (i+1)
  | 0 => e
  | i+1 => promote L (push e i)

theorem push_inj (e : F →* T L F) (he : Function.Injective e) (i : ℕ) :
    Function.Injective (push e i) := by
  induction i with
  | zero => exact he
  | succ i ih => exact promote_inj (L := L) _ ih

variable (L) in
def inner : ∀ i : ℕ, F →* stage L i
  | 0 => MonoidHom.id F
  | i+1 => (nest L).comp (inner i)

variable (L) in
def move : ∀ i : ℕ, T L F →* stage L (i+1)
  | 0 => MonoidHom.id _
  | i+1 => (nest L).comp (move i)

theorem natural (e : F →* T L F) (i : ℕ) (z : F) :
    move L i (e z) = push e i (inner L i z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change nest L (move L i (e z)) = promote L (push e i) (nest L (inner L i z))
    rw [promote_nest, ih]

theorem next (i : ℕ) (z : F) : move L i (nest L z) = inner L (i+1) z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change nest L (move L i (nest L z)) = nest L (inner L (i+1) z)
    exact congrArg (nest L) ih

end Tower
end K516

import K1352.Base
import Mathlib.Data.Finset.Union

namespace K1352
structure Forest {I : Type} (T : I → Theory) (X : Type) where
  m : ∀ i, Model (T i) X
  v : ℕ → X
  root : X → Option I
  kids : X → Finset X
  ht : X → ℕ
  vinj : Function.Injective v
  vroot : ∀ n, root (v n) = none
  isVar : ∀ x, root x = none → ∃ n, x = v n
  vkids : ∀ n, kids (v n) = ∅
  lower : ∀ {x y}, y ∈ kids x → ht y < ht x
  alien : ∀ {x y i}, root x = some i → y ∈ kids x → root y ≠ some i
  free : ∀ {Y : Type} (i : I) (B : Model (T i) Y) (a : X → Y),
    ∃ f : X → Y, Pres (m i) B f ∧ ∀ z, root z ≠ some i → f z = a z
  det : ∀ {Y : Type} {i : I} {B : Model (T i) Y} {f g : X → Y} {x : X},
    root x = some i → Pres (m i) B f → Pres (m i) B g →
    (∀ y ∈ kids x, f y = g y) → f x = g x
  ess : ∀ {x y : X} {i : I}, root x = some i → y ∈ kids x →
    ∃ f g : X → X, Pres (m i) (m i) f ∧ Pres (m i) (m i) g ∧
      (∀ z, root z ≠ some i → z ≠ y → f z = g z) ∧ f x ≠ g x

variable {I X Y Z : Type} {T : I → Theory} {R : Theory}
theorem Pres.ident (M : Model R X) : Pres M M id := by intro i a; rfl
theorem Pres.comp {M : Model R X} {N : Model R Y} {P : Model R Z} {f : X → Y} {g : Y → Z}
    (hg : Pres N P g) (hf : Pres M N f) : Pres M P (g ∘ f) := by
  intro i a
  simp only [Function.comp_apply, hf i a]
  exact hg i _

namespace Forest
variable (F : Forest T X)
def supported (x : X) (s : Set ℕ) : Prop :=
  ∀ (f g : X → X), Endo F.m f → Endo F.m g → (∀ n ∈ s, f (F.v n) = g (F.v n)) → f x = g x
def ground (x : X) := F.supported x ∅
abbrev Unary := {x : X // F.supported x {0} ∧ ¬ F.ground x}
end Forest
end K1352

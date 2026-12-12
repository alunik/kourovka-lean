import K2180.GenericPorts
import K2180.GenericAction

/-! The actual permutations of the orbit after simultaneous substitution.
The old static letters, old marked generator and both ports occur among
the fixed arrows when making the generic choice. -/

noncomputable section
namespace K2180.Generic
open Set Ports History
open scoped Classical

variable {α ι κ : Type} {d : ℕ}

def constants (s : Tuple d) (C : κ → Chart) : (Fin d ⊕ κ) → Chart
  | .inl a => (s a).toHomeomorph.toOpenPartialHomeomorph
  | .inr j => C j

def system (s : Tuple d) (a : Fin d) (C : κ → Chart) (B : Copies α ι) :=
  portSystem (constants s C) B (s a)

def cost (B : Copies α ι) (a : Fin d) (i : ι) (x : ℝ) (b : Fin d) (y : ℝ) : ℤ :=
  if b = a then weight B i x y else 0

def marked (s : Tuple d) (a : Fin d) (B : Copies α ι) (p : ι → Line) (f : Env ι) : Tuple d :=
  Function.update s a (modify B (s a) p (assigned f))

variable {B : Copies α ι} {s : Tuple d} {a : Fin d} {p : ι → Line} {f : Env ι}

theorem marked_passage (h : Carries B (s a) p) (C : κ → Chart)
    (f : Env ι) (i : ι) (x : ℝ) (b : Fin d) (y : ℝ) :
    Passage (system s a C B) f i x y (marked s a B p f b y) (cost B a i x b y) := by
  by_cases hb : b = a
  · subst b
    simp only [marked,Function.update_self,cost]
    exact modified_passage _ h f i x y
  · simp only [marked,Function.update_of_ne hb,cost,ite_eq_right hb]
    exact Passage.fixed (C := system s a C B) (.inl (.inl (.inl b))) (y := y) (mem_univ _)

def permOn (O : Set ℝ) (g : Line) (h : ∀ y, g y ∈ O ↔ y ∈ O) : Equiv.Perm O where
  toFun y := ⟨g y.val,(h _).mpr y.property⟩
  invFun y := ⟨g.symm y.val,(h _).mp (by rw [OrderIso.apply_symm_apply]; exact y.property)⟩
  left_inv y := Subtype.ext (g.symm_apply_apply y.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)

def orbits (h : Carries B (s a) p) (C : κ → Chart)
    (f : Env ι) (i : ι) (x : ℝ) (b : Fin d) :
    Equiv.Perm (Orbit (system s a C B) f x) :=
  permOn _ (marked s a B p f b) fun y =>
    let hy := (marked_passage h C f i x b y).orbit
    ⟨fun h' => orbit_trans h' (orbit_symm hy),fun h' => orbit_trans h' hy⟩

def packet (h : Carries B (s a) p) (C : κ → Chart)
    (f : Env ι) (i : ι) (x : ℝ)
    (box : Orbit (system s a C B) f x → Recursion.Chart) (sep : Recursion.Separated box) :
    Fibers (Orbit (system s a C B) f x) d :=
  ⟨box,sep,orbits h C f i x⟩

theorem packet_height (h : Carries B (s a) p) (C : κ → Chart)
    (f : Env ι) (i : ι) (x : ℝ)
    (box : Orbit (system s a C B) f x → Recursion.Chart) (sep : Recursion.Separated box)
    (hg : Regular (system s a C B) f x) (b : Fin d)
    (y : Orbit (system s a C B) f x) :
    cost B a i x b y.val =
      height (system s a C B) f i x ((packet h C f i x box sep).act b y).val -
      height (system s a C B) f i x y.val :=
  (marked_passage h C f i x b y.val).count hg

end K2180.Generic

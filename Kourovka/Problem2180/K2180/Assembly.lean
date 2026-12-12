import K2180.History
import K2179.Stages
import K2179.Guarded
import K2179.Barriers

/-! The marking of the signed line, and the finite-step to global assembly. -/
namespace K2180
open History Set
noncomputable section

namespace Base
open K2179.Recurrence K2179.Selectors K2179.Stages
abbrev Alphabet := K2179.Stages.Alphabet

theorem available : Nonempty Alphabet := K2179.Stages.alphabet

variable (A : Alphabet)

def ref : Fin A.d := A.index (some (K2179.Static.marked ternary A.r))
def extra : Fin A.d := A.index none
def tuple (a : Line) : Tuple A.d := fun i => (A.index.symm i).elim a A.B

theorem aux (a : Line) : tuple A a (extra A) = a := by simp [extra, tuple]

theorem static (a : Line) (i : Window A.r × Bool) :
    tuple A a (A.index (some i)) = A.B i := by simp [tuple]

theorem different : extra A ≠ ref A := by
  unfold extra ref
  intro h
  cases A.index.injective h

theorem marked (a : Line) : tuple A a (ref A) ≠ 1 := by
  rw [ref, static]
  exact K2179.Static.generator_ne_one A.generators

/-- The original signed grid with any required separation and aligned
child sites. The cut sets can be iterated, with a finite selector at each step. -/
theorem children {P : ℤ → Prop} {r : ℕ} (hP : Cuts ternary P r)
    (D : ℤ) (hD : 0 ≤ D) :
    ∃ Q : ℤ → Prop, ∃ s : ℕ, Cuts ternary Q s ∧ (∀ t, Q t → P t) ∧
      ∃ n : ℕ, Finite (Window n) ∧ ∃ f : Window n → Plan,
        ∀ p d, Parent ternary Q p d → Fits ternary P D p d (f (word ternary n p)) :=
  guarded_coarsening hP ternary_quasiPeriodic D hD

def Over (s : Tuple A.d) (π : ℝ → ℝ) : Prop :=
  Function.Surjective π ∧ Monotone π ∧
  ∀ i, i ≠ extra A → ∀ x, π (s i x) = tuple A 1 i (π x)

theorem over_start (a : Line) : Over A (tuple A a) id := by
  refine ⟨Function.surjective_id, monotone_id, ?_⟩
  intro i hi x
  obtain ⟨k, rfl⟩ := A.index.surjective i
  cases k with
  | none => exact False.elim (hi rfl)
  | some j => rw [static, static]; rfl

theorem over_marked {s : Tuple A.d} {π : ℝ → ℝ} (h : Over A s π) :
    s (ref A) ≠ 1 := by
  intro he
  apply marked A 1
  ext x
  obtain ⟨y,rfl⟩ := h.1 x
  rw [← h.2.2 _ (different A).symm, he]
  rfl

theorem over_lift {s t : Tuple A.d} {π : ℝ → ℝ} (h : Over A s π)
    (p : Collapse s t) : Over A t (π ∘ p.π) := by
  refine ⟨h.1.comp p.onto, h.2.1.comp p.mono, ?_⟩
  intro i hi x
  simp only [Function.comp_apply, p.letters, h.2.2 _ hi]

theorem over_patch {s t : Tuple A.d} {π : ℝ → ℝ} (h : Over A s π)
    (e : ∀ i, i ≠ extra A → t i = s i) : Over A t π := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro i hi x
  rw [e i hi]
  exact h.2.2 _ hi x

end Base

namespace Assembly
variable {d : ℕ}

/-- A request is represented by three fixed words. -/
structure Request (d : ℕ) where
  target : Word d
  repair : Word d
  chart : Word d

def Meets (s : Tuple d) (i : Fin d) (r : Request d) :=
  Correct s i r.target r.repair r.chart

def Keeps (i : Fin d) (r : Request d) (s t : Tuple d) :=
  Relation.ReflTransGen (Operation i r.target r.repair r.chart) s t

theorem Keeps.meets {i : Fin d} {r : Request d} {s t : Tuple d}
    (k : Keeps i r s t) (h : Meets s i r) : Meets t i r := persist k h

/-- A finite construction step places all descendants of a child
inside its parent. The pointwise changes between the new base point and
each descendant need only preserve the new record. -/
structure Placement (U V : Set (Tuple d)) (i : Fin d) (g : Word d) where
  root : Tuple d
  repair : Word d
  chart : Word d
  h₀ : Line
  sub : V ⊆ U
  fixed : h₀ = eval root chart * root i * (eval root chart)⁻¹
  acted : eval root g = eval root repair * h₀ * (eval root repair)⁻¹
  path : ∀ t ∈ V, Keeps i ⟨g, repair, chart⟩ root t

theorem Placement.read {U V : Set (Tuple d)} {i : Fin d} {g : Word d}
    (p : Placement U V i g) (t : Tuple d) (ht : t ∈ V) :
    eval t g = eval t (p.repair ++ p.chart) * t i * (eval t (p.repair ++ p.chart))⁻¹ := by
  have h : Correct p.root i g p.repair p.chart := by
    rw [correct_iff, ← p.fixed]
    exact p.acted
  rw [← conjugating_eval]
  exact persist (p.path t ht) h

variable (A : Base.Alphabet)

/-- The carrier stores actual tuples, including those after enlargement. -/
structure Atlas where
  places : Set (Set (Tuple A.d))
  init : ∃ U ∈ places, Base.tuple A 1 ∈ U
  inhabited : ∀ U ∈ places, U.Nonempty
  descends : ∀ U ∈ places, ∀ t ∈ U, ∃ π, Base.Over A t π

def CanPlace (B : Atlas A) : Prop :=
  ∀ U ∈ B.places, ∀ g : Word A.d, ∀ s ∈ U, eval s g ≠ 1 →
    ∃ V ∈ B.places, Nonempty (Placement U V (Base.ref A) g)

def make (B : Atlas A) (step : CanPlace A B) : Scheme Line A.d where
  stages := B.places
  start := by obtain ⟨U,hU,_⟩ := B.init; exact ⟨U,hU⟩
  inhabited := B.inhabited
  mark := Base.ref A
  marked := by
    intro U hU t ht
    obtain ⟨π,h⟩ := B.descends _ hU _ ht
    exact Base.over_marked A h
  refine := by
    intro U hU g s hs hm
    obtain ⟨V,hV,⟨p⟩⟩ := step _ hU g s hs hm
    exact ⟨V,hV,p.sub,p.repair ++ p.chart,p.read⟩

theorem answer_of_placement (B : Atlas A) (step : CanPlace A B) : Question :=
  answer_of_scheme (make A B step)

#print axioms answer_of_placement
end Assembly
end
end K2180

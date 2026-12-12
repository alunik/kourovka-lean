import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! A finite incidence argument for the polygon estimate. -/

noncomputable section
open Finset

namespace K2148

/-- A mass supported at one vertex. -/
def diagramMass {V A : Type} [DecidableEq V] [Zero A] (x : V) (a : A) (v : V) : A :=
  if x = v then a else 0

/-- Each oriented internal edge contributes with opposite signs at its ends. -/
def diagramDiv {V E A : Type} [DecidableEq V] [Fintype E] [AddCommGroup A]
    (src dst : E → V) (f : E → A) (v : V) : A :=
  ∑ e, (diagramMass (src e) (f e) v - diagramMass (dst e) (f e) v)

/-- Each occurrence of a power contributes one terminal. -/
def diagramTerm {V : Type} [DecidableEq V] (k : List ℤ) (n : ℝ)
    (terminal : Fin k.length → V) (v : V) : ℝ :=
  ∑ i, diagramMass (terminal i) (n * (k.get i : ℝ)) v

/-- Finite incidence data from the marked triangles. -/
structure Network (k : List ℤ) (n B : ℝ) (g : ℕ) where
  Node : Type
  Edge : Type
  [nodes : Fintype Node]
  [edges : Fintype Edge]
  [decNode : DecidableEq Node]
  src : Edge → Node
  dst : Edge → Node
  terminal : Fin k.length → Node
  weight : Edge → ℝ
  nodeBound : (∑ v, |diagramDiv src dst weight v + diagramTerm k n terminal v|) ≤
    B * (4 * (g : ℝ) + 3 * (k.length : ℝ))

attribute [instance] Network.nodes Network.edges Network.decNode

/-- The prohibited flow would balance terminal corrections -k[i] and k[i]
and shorten the expression for the central element. -/
structure Diagram (k : List ℤ) (n B : ℝ) (g : ℕ) extends Network k n B g where
  minimal : ∀ i j : Fin k.length, i ≠ j → ¬ ∃ f : Edge → ℤ, ∀ v,
    diagramDiv src dst f v =
      diagramMass (terminal i) (k.get i) v - diagramMass (terminal j) (k.get i) v

namespace Diagram

variable {k : List ℤ} {n B : ℝ} {g : ℕ} (d : Diagram k n B g)

/-- Any integral amount can be transported along a chain of internal edges. -/
def Linked (x y : d.Node) : Prop :=
  ∀ a : ℤ, ∃ f : d.Edge → ℤ, ∀ v, diagramDiv d.src d.dst f v =
    diagramMass x a v - diagramMass y a v

theorem linked_refl (x : d.Node) : d.Linked x x := by
  intro a
  refine ⟨fun _ => 0, fun v => ?_⟩
  simp [diagramDiv, diagramMass]

theorem linked_trans {x y z : d.Node} (hxy : d.Linked x y) (hyz : d.Linked y z) :
    d.Linked x z := by
  intro a
  obtain ⟨f, hf⟩ := hxy a
  obtain ⟨f', hf'⟩ := hyz a
  refine ⟨fun e => f e + f' e, fun v => ?_⟩
  have addMass (x : d.Node) (a b : ℤ) :
      diagramMass x (a+b) v = diagramMass x a v + diagramMass x b v := by
    by_cases h : x = v <;> simp [diagramMass, h]
  calc
    _ = diagramDiv d.src d.dst f v + diagramDiv d.src d.dst f' v := by
      unfold diagramDiv
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [addMass, addMass, add_sub_add_comm]
    _ = _ := by rw [hf, hf', sub_add_sub_cancel]

theorem linked_symm {x y : d.Node} (h : d.Linked x y) : d.Linked y x := by
  intro a
  obtain ⟨f, hf⟩ := h (-a)
  refine ⟨f, fun v => ?_⟩
  rw [hf]
  have negMass (w : d.Node) : diagramMass w (-a) v = -diagramMass w a v := by
    by_cases hw : w = v <;> simp [diagramMass, hw]
  rw [negMass, negMass, neg_sub_neg]

theorem linked_edge (e : d.Edge) : d.Linked (d.src e) (d.dst e) := by
  classical
  intro a
  refine ⟨fun u => if u = e then a else 0, fun v => ?_⟩
  unfold diagramDiv
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [hb, diagramMass]
  · simp

theorem unique_terminal {i j : Fin k.length} (h : d.Linked (d.terminal i) (d.terminal j)) :
    i = j := by
  by_contra hij
  exact d.minimal i j hij (h (k.get i))

/-- A component with a nonnegative terminal gets potential +1.
All other components get potential -1. -/
def PositiveComponent (v : d.Node) : Prop :=
  ∃ i : Fin k.length, 0 ≤ n * (k.get i : ℝ) ∧ d.Linked (d.terminal i) v

def potential (v : d.Node) : ℝ := by
  classical
  exact if d.PositiveComponent v then 1 else -1

theorem positive_iff {x y : d.Node} (h : d.Linked x y) :
    d.PositiveComponent x ↔ d.PositiveComponent y := by
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, d.linked_trans hx h⟩
  · rintro ⟨i, hi, hy⟩
    exact ⟨i, hi, d.linked_trans hy (d.linked_symm h)⟩

theorem potential_equal {x y : d.Node} (h : d.Linked x y) :
    d.potential x = d.potential y := by
  by_cases hx : d.PositiveComponent x
  · simp [potential, hx, (d.positive_iff h).mp hx]
  · simp [potential, hx, mt (d.positive_iff h).mpr hx]

theorem potential_le (v : d.Node) (r : ℝ) : d.potential v * r ≤ |r| := by
  by_cases hv : d.PositiveComponent v
  · simpa [potential, hv] using le_abs_self r
  · simpa [potential, hv] using neg_le_abs r

theorem terminal_sign (i : Fin k.length) :
    d.potential (d.terminal i) * (n * (k.get i : ℝ)) = |n * (k.get i : ℝ)| := by
  by_cases hi : 0 ≤ n * (k.get i : ℝ)
  · have hp : d.PositiveComponent (d.terminal i) := ⟨i, hi, d.linked_refl _⟩
    rw [abs_of_nonneg hi]
    simp [potential, hp]
  · have hm : ¬d.PositiveComponent (d.terminal i) := by
      rintro ⟨j, hj, hji⟩
      obtain rfl := d.unique_terminal hji
      exact hi hj
    rw [abs_of_neg (lt_of_not_ge hi)]
    simp [potential, hm]

theorem potential_mass (x : d.Node) (a : ℝ) :
    ∑ v, d.potential v * diagramMass x a v = d.potential x * a := by
  simp [diagramMass, mul_ite]

/-- The pairing with every internal edge vanishes, including loops. -/
theorem internal_cancel :
    ∑ v, d.potential v * diagramDiv d.src d.dst d.weight v = 0 := by
  simp_rw [diagramDiv, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, d.potential_mass, d.potential_mass,
    d.potential_equal (d.linked_edge e), sub_self]

theorem terminals_pairing (hn : 0 ≤ n) :
    ∑ v, d.potential v * diagramTerm k n d.terminal v =
      n * (k.map fun a : ℤ => |(a : ℝ)|).sum := by
  simp_rw [diagramTerm, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fin.sum_univ_fun_getElem k (fun a : ℤ => |(a : ℝ)|),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [d.potential_mass, d.terminal_sign, abs_mul, abs_of_nonneg hn]
  rfl

include d in
/-- The sum of absolute terminal weights is controlled by the node errors. -/
theorem estimate (hn : 0 ≤ n) :
    n * (k.map fun a : ℤ => |(a : ℝ)|).sum ≤ B * (4 * (g : ℝ) + 3 * (k.length : ℝ)) := by
  calc
    _ = ∑ v, d.potential v *
        (diagramDiv d.src d.dst d.weight v + diagramTerm k n d.terminal v) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, d.internal_cancel, zero_add, d.terminals_pairing hn]
    _ ≤ ∑ v, |diagramDiv d.src d.dst d.weight v + diagramTerm k n d.terminal v| :=
      Finset.sum_le_sum fun v _ => d.potential_le v _
    _ ≤ _ := d.nodeBound

end Diagram
end K2148

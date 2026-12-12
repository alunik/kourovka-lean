import K2148.Polygon
import K2148.Weights

/-!
# Ordered, weighted marks on the sides of every triangle in the base group
-/

noncomputable section
namespace K2148
open Correction

/-- A geometric marking with a uniform triangle bound. Each list records
cosets in order of encounter and their signed real weights. -/
structure Marking (G C : Type) [Group G] [MulAction G C] [DecidableEq C] (B : ℝ) where
  d : G → G → ℕ
  δ : G → C → ℕ
  marks : G → G → List (C × ℝ)
  self : ∀ a, marks a a = []
  translate : ∀ t a b, marks (t * a) (t * b) =
    (marks a b).map (fun v => (t • v.1, v.2))
  reverse : ∀ a b, marks b a = (marks a b).reverse.map (fun v => (v.1, -v.2))
  ordered : ∀ a b, OrderedSide d δ a b ((marks a b).map Prod.fst)
  triangle : ∀ a b c, (∑ x ∈ ((marks a b ++ marks b c ++ marks c a).map Prod.fst).toFinset,
    |score (marks a b) x + score (marks b c) x + score (marks c a) x|) ≤ B

namespace Marking
variable {G C Q D I : Type} [Group Q] [Group G] [MulAction G C] [DecidableEq C] {B : ℝ}

/-- The decorated boundary, read from a given starting point. -/
inductive Walk (M : Marking G C B) (p : Q →* G) (F : D → ℝ) (A : I → ℝ) :
    G → List (RawSide Q G C D I) → Prop where
  | nil (a) : Walk M p F A a []
  | cons {a : G} {s : RawSide Q G C D I} {w : List (RawSide Q G C D I)}
      (start : s.start = a)
      (weighted : signed F A s.marks = M.marks a (a * p s.label))
      (tail : Walk M p F A (a * p s.label) w) : Walk M p F A a (s :: w)

/-- Every tag on the boundary, counted with multiplicity. -/
def boundaryTags (w : List (RawSide Q G C D I)) : Multiset (Tag D I) :=
  ↑(w.flatMap fun s => s.marks.map Prod.snd)

end Marking
end K2148

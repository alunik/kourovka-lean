import K2148.Boundary
import K2148.Incidence

/-!
# From the incidence of a marked polygon to the correction rule

All geometric input is fixed before any flow is chosen. The fan and the
boundary use the same named edge ends and terminal indices. The surjection π
with kernel N represents the current quotient of the initial group.
-/

namespace K2148

open Correction Polygon

variable {E : Type} [Group E]

/-- A static certificate. Only the original relation is part of the input.
The incidence field checks ordered coset lists and multisets of edge ends. -/
structure Polygon.Certificate (N : Subgroup E) (z u : E) (r : ℤ)
    (L : List (E × E)) (T : List (E × ℤ)) (n B : ℝ) where
  Q : Type
  G : Type
  C : Type
  [groupQ : Group Q]
  [groupG : Group G]
  [action : MulAction G C]
  [decCoset : DecidableEq C]
  π : E →* Q
  onto : Function.Surjective π
  kernel : ∀ x, x ∈ N ↔ π x = 1
  relation : (handles L * holes T u)⁻¹ * z ^ r ∈ N
  p : Q →* G
  d : G → G → ℕ
  δ : G → C → ℕ
  base : C
  f : C → Q
  equiv : Equivariant p f
  power : f base = π u
  net : Network (T.map Prod.snd) n B L.length
  H : List (Handle E G C net.Edge)
  P : List (Hole E G C net.Edge (Fin (T.map Prod.snd).length))
  letters : H.map Handle.letters = L
  conjugates : P.map (Hole.pairData (T.map Prod.snd).get) = T
  terminals : P.map Hole.index = List.ofFn id
  incidence : Incidence net p d δ
    (H.flatMap (Handle.sides (Fin (T.map Prod.snd).length) π p) ++
     P.flatMap (Hole.sides π p base u (T.map Prod.snd).get))

attribute [instance] Polygon.Certificate.groupQ Polygon.Certificate.groupG
  Polygon.Certificate.action Polygon.Certificate.decCoset

/-- Existence of a marked polygon with the specified original boundary. -/
def MarkedPolygon (N : Subgroup E) (z u : E) (r : ℤ) (L : List (E × E))
    (T : List (E × ℤ)) (n B : ℝ) : Prop :=
  Nonempty (Polygon.Certificate N z u r L T n B)

variable {N : Subgroup E} {z u : E} {r : ℤ} {L : List (E × E)}
  {T : List (E × ℤ)} {n B : ℝ}

private theorem polygon_products {Q G C : Type} [Group Q] [Group G] [MulAction G C]
    [DecidableEq C] {k : List ℤ} {g : ℕ} {net : Network k n B g} {p : Q →* G}
    {d : G → G → ℕ} {δ : G → C → ℕ} {f : C → Q}
    {w : List (RawSide Q G C net.Edge (Fin k.length))}
    {F : net.Edge → ℤ} {A : Fin k.length → ℤ}
    (hf : Equivariant p f) (hi : Incidence net p d δ w) (hb : net.Balanced F A) :
    corrected f F A w = original F A w :=
  Fan.preserved hf (hi.fan hb)

/-- The incident marks dictate all corrections on all sides. Opposite sides
stay inverse and the updated fan has the same product in the current quotient.
Lifting the forward letters produces the required competing relation. -/
theorem MarkedPolygon.realizable (h : MarkedPolygon N z u r L T n B) :
    Realizable N z u r L T n B := by
  obtain ⟨c⟩ := h
  refine ⟨c.net, fun F A hb => ?_⟩
  let σ := Function.surjInv c.onto
  have hσ : ∀ x, c.π (σ x) = x := Function.surjInv_eq c.onto
  let U := c.H.map (Handle.lifted c.π σ c.f F A)
  let S := c.P.map (Hole.lifted c.π σ c.f F A (T.map Prod.snd).get)
  refine ⟨U, S, ?_, ?_, ?_, ?_⟩
  · simpa only [U, List.length_map] using congrArg List.length c.letters
  · simpa only [S, List.length_map] using congrArg List.length c.conjugates
  · have hfan := polygon_products c.equiv c.incidence hb
    have preserved : c.π (handles U * holes S u) = c.π (handles L * holes T u) := by
      rw [map_mul, map_mul]
      unfold U S
      rw [← Handle.corrected_product hσ c.equiv,
        ← Hole.corrected_product hσ c.equiv c.power, ← corrected_append, hfan,
        original_append, Handle.original_product, Hole.original_product,
        c.letters, c.conjugates]
    have hrel := (c.kernel _).mp c.relation
    apply (c.kernel _).mpr
    rw [map_mul, map_inv] at hrel ⊢
    rw [preserved]
    exact hrel
  · exact Hole.exponents c.π σ c.f F A (T.map Prod.snd).get c.P c.terminals

end K2148

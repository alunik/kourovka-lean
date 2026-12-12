import K2179.Units
import K2179.Static
import K2179.Frozen
import K2179.Geometry

/-! A concrete fixed alphabet and the stage invariant of the proof. A
parameter is indexed by the midpoint of its tile on the doubled grid.
The initial stage, common nonidentity mark, displacement, dyadic
preservation and reduction to the moving-word step are unconditional. -/
namespace K2179.Stages
open K2179.Recurrence K2179.Selectors K2179.Units
open K2179.Readout (Geometry Layout)
noncomputable section

abbrev Grid := Stage ℤ
abbrev Values := ℤ → Parameter

def occurs (G : Grid) (n : ℤ) : Occ := ⟨2*n+1,G.pos n⟩

def Marked (G : Grid) (m : ℤ) : Prop :=
  ∃ (n : ℤ) (u v : Sep.Word), G.tile n = m ∧ Rotations.Interior u ∧ Rotations.Interior v ∧
    ∀ q x, (G.letter n).F q false (Sep.front u x) = Sep.front v (q false x)

/-- Units are counted from their physical left endpoint, in either
orientation. Each label is read at the centre, in tile coordinates. -/
structure Tiling (G : Grid) (P : ℤ → Prop) (r R : ℕ) : Prop where
  cuts : Cuts ternary P r
  centres : ∀ n, ∃ d : ℤ, Next P (G.tile n - d) (G.tile n + d) ∧
    G.tile n - d ≤ 2*n ∧ 2*n + 2 ≤ G.tile n + d
  direction : ∀ n, G.pos n = ternary (G.tile n)
  finite_rule : ∀ n m, word ternary R (occurs G n) = word ternary R (occurs G m) →
    G.letter n = G.letter m
  distinguished : ∀ m, Midpoint P m → Marked G m

def Good (G : Grid) : Prop := ∃ P r R, Tiling G P r R

def initial : Grid where
  tile n := 2*n+1
  pos n := ternary (2*n+1)
  letter _ := Frozen.initial [false,true]

theorem first : Good initial := by
  let P := fun t : ℤ => t % 2 = 0
  have gap {m d : ℤ} (h : Next P (m-d) (m+d)) : d = 1 := by
    obtain ⟨hl,_,hp,h⟩ := h
    unfold P at *
    by_contra hn
    exact h (m-d+2) (by omega) (by omega) (by omega)
  refine ⟨P,0,0,initial_cuts _,?_,fun _ => rfl,fun _ _ _ => rfl,?_⟩
  · intro n
    change ∃ d : ℤ, Next P (2*n+1-d) (2*n+1+d) ∧ _ ∧ _
    refine ⟨1,?_,?_,?_⟩
    · unfold Next P
      refine ⟨by omega,by omega,by omega,?_⟩
      intro t h₁ h₂
      omega
    · change 2*n+1-1 ≤ 2*n
      omega
    · change 2*n+2 ≤ 2*n+1+1
      omega
  · rintro m ⟨d,hd⟩
    have h := gap hd
    have hm := hd.1
    unfold P at hm
    refine ⟨m / 2,[false,true],[false,true],?_,by simp [Rotations.Interior],
      by simp [Rotations.Interior],fun q x => Frozen.initial_in _ q false x⟩
    change 2*(m/2)+1=m
    omega

structure Alphabet where
  r : ℕ
  hr : 1 ≤ r
  spaced : Spaced ternary r 10
  B : Window r × Bool → Line
  generators : LocalRules.GeneratorFamily ternary r Static.H Static.basic B
  d : ℕ
  index : Option (Window r × Bool) ≃ Fin d

theorem alphabet : Nonempty Alphabet := by
  obtain ⟨r,hr,hs,B,hB⟩ := Static.static_generators ternary_quasiPeriodic
  let _ := Fintype.ofFinite (Option (Window r × Bool))
  exact ⟨⟨r,hr,hs,B,hB,_,Fintype.equivFin _⟩⟩

namespace Alphabet

variable (A : Alphabet)

def tuple (G : Grid) (q : Values) (k : Fin A.d) : Line :=
  (A.index.symm k).elim (G.extra q) A.B

theorem extra (G : Grid) (q : Values) :
    A.tuple G q (A.index none) = G.extra q := by simp [tuple]

theorem static (G : Grid) (q : Values) (i : Window A.r × Bool) :
    A.tuple G q (A.index (some i)) = A.B i := by simp [tuple]

theorem movement (G : Grid) (q : Values) (i : Fin A.d) (x : ℝ) :
    |A.tuple G q i x - x| ≤ 4 := by
  obtain ⟨k,rfl⟩ := A.index.surjective i
  cases k with
  | none =>
    rw [A.extra]
    exact (bounded _ _).trans (by norm_num)
  | some k =>
    rw [A.static]
    exact Static.generator_displacement A.generators k x

theorem dyadic (G : Grid) (q : Values) (i : Fin A.d) (x : ℝ) :
    A.tuple G q i x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  obtain ⟨k,rfl⟩ := A.index.surjective i
  cases k with
  | none => rw [A.extra]; exact Units.preserves _ _
  | some k => rw [A.static]; exact Static.generator_preserves A.generators k x

def stage (G : Grid) := Set.range (A.tuple G)
def stages := A.stage '' {G | Good G}

theorem starts : A.stages.Nonempty := ⟨_,initial,first,rfl⟩

theorem inhabited : ∀ U ∈ A.stages, U.Nonempty := by
  rintro _ ⟨G,_,rfl⟩
  exact ⟨_,fun _ => Units.empty,rfl⟩

theorem marked : ∃ i, ∀ U ∈ A.stages, ∀ s ∈ U, s i ≠ 1 := by
  refine ⟨A.index (some (Static.marked ternary A.r)),?_⟩
  rintro _ ⟨G,_,rfl⟩ _ ⟨q,rfl⟩
  rw [A.static]
  exact Static.generator_ne_one A.generators

/-- The moving-word step for the given alphabet, proved in Shortening.
Every chart and target in the layout is at a single finite stage. -/
def MovingStep : Prop :=
  ∀ G, Good G → ∀ g : K2179.Word A.d,
    (∃ q, K2179.eval (A.tuple G q) g ≠ 1) →
    ∃ ps, ∀ N : ℕ, 0 < N →
      Nonempty (Layout (A.index none) A.stages (A.stage G) g N ps)

def geometry (step : A.MovingStep) : Geometry A.d where
  a := A.index none
  stages := A.stages
  start := A.starts
  inhabited := A.inhabited
  marked := A.marked
  spatial := by
    rintro _ ⟨G,hG,rfl⟩ g
    by_cases h : ∃ q, K2179.eval (A.tuple G q) g ≠ 1
    · exact step G hG g h
    · push Not at h
      refine ⟨[],fun n _ => ⟨⟨Empty,Empty.elim,Empty,[],Empty.elim,fun l => l.elim,
        Empty.elim,rfl,?_⟩⟩⟩
      intro _
      refine ⟨_,⟨G,hG,rfl⟩,Set.Subset.rfl,?_⟩
      rintro _ ⟨q,rfl⟩
      exact ⟨Empty.elim,by simp [h],fun l => l.elim⟩

theorem answer (step : A.MovingStep) : Question :=
  Readout.answer_of_geometry (A.geometry step)

end Alphabet

theorem answer_of_moving (step : ∀ A : Alphabet, A.MovingStep) : Question := by
  obtain ⟨A⟩ := alphabet
  exact A.answer (step A)

#print axioms first
#print axioms alphabet
#print axioms answer_of_moving
end
end K2179.Stages

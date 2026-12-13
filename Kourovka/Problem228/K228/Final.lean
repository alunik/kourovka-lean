import K228.FinalUnion

namespace K228
universe u

namespace Final

structure Successor (A : Stage.{u}) where
  B : Stage.{u}
  f : A.T →* B.T
  mono : StrictMono f
  solve : ∀ a x y : A.T, 1 < a → N a x → N a y → Meets (f x) (f y)

theorem successor_exists (A : Stage.{u}) (h : Round A.T) : Nonempty (Successor A) := by
  obtain ⟨H, grp, ord, left, right, f, mono, solve⟩ := h
  exact ⟨⟨@Stage.mk H grp ord left right, f, mono, solve⟩⟩

variable (A : Stage.{u}) (d : ∀ X : Stage.{u}, Successor X)

def stages : ℕ → Stage.{u}
  | 0 => A
  | n + 1 => (d (stages n)).B

def sequence : Chain.{u} where
  A := stages A d
  step n := (d (stages A d n)).f
  mono n := (d (stages A d n)).mono
  solve n := (d (stages A d n)).solve

end Final

/-- Iterating the enlargement supplies a pro-orderable host in the same universe. -/
theorem final_of_round {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (h : ∀ (J : Type u) [Group J] [LinearOrder J] [MulLeftMono J] [MulRightMono J], Round J) :
    Answer G := by
  let A : Final.Stage.{u} := @Final.Stage.mk G inferInstance inferInstance inferInstance inferInstance
  let d (X : Final.Stage.{u}) := Classical.choice (Final.successor_exists X (h X.T))
  exact (Final.sequence A d).ownsAnswer

end K228

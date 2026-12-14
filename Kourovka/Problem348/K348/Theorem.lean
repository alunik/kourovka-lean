import K348.Bounds
import K348.Tower
import K348.Converse
import K348.Local

set_option autoImplicit false
universe u
namespace K348

/-- Plotkin 3.48. A hereditary radical is indecomposable exactly when every
chain of safe pairs misses at least one group of the radical. -/
theorem classification (R : Cls.{u}) (hr : Radical R) (hn : Nonunit R) :
    Indecomposable R ↔ ¬ ∃ C : Set Vertex.{u}, Cover R C := by
  constructor
  · rintro ⟨_, _, hi⟩ ⟨C, hc⟩
    obtain ⟨X, Y, hx, hy, nx, ny, he⟩ := decompose_of_cover hr hc (bounds_of_cover hr hn hc)
    exact hi X Y hx hy nx ny he
  · intro h
    exact ⟨hr, hn, fun _ _ hx hy nx ny he => h (cover_of_product hx hy nx ny he)⟩

/-- In the locally finite p-case the chain can be tested on locally finite
p-groups. The only extension tables needed in the exclusion also belong to this
ambient class, by `extension_p`. -/
theorem classification_p (p : ℕ) [Fact p.Prime] (R : Cls.{u}) (hr : Radical R) (hn : Nonunit R)
    (hp : ∀ (G : Type u) [Group G], R G → LocFinP p G) :
    Indecomposable R ↔ ¬ ∃ C : Set Vertex.{u}, Cover R C ∧
      ∀ v ∈ C, LocFinP p v.A ∧ LocFinP p v.B := by
  rw [classification R hr hn]
  constructor
  · rintro h ⟨C, hc, _⟩
    exact h ⟨C, hc⟩
  · rintro h ⟨C, hc⟩
    refine h ⟨C, hc, fun v hv => ?_⟩
    obtain ⟨_, _, ha, hb, _⟩ := hc.safe v hv
    exact ⟨hp _ ha, hp _ hb⟩

end K348

import Kohl.Basic

/-! Transfer between a subgroup orbit relation and an equivalence closure. -/
namespace Kohl.Encoding

variable {s : Set (Equiv.Perm ℤ)}

theorem stay (x : ℤ) : Related s x x :=
  ⟨1, (Subgroup.closure s).one_mem, rfl⟩

theorem undo {x y : ℤ} (h : Related s x y) : Related s y x := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹, (Subgroup.closure s).inv_mem hg, g.symm_apply_apply x⟩

theorem compose {x y z : ℤ} (h : Related s x y) (k : Related s y z) : Related s x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := k
  exact ⟨f * g, (Subgroup.closure s).mul_mem hf hg, rfl⟩

theorem project_orbit (π : ℤ → Node)
    (h : ∀ g ∈ s, ∀ x, Conn (π x) (π (g x))) (x y : ℤ) (e : Related s x y) :
    Conn (π x) (π y) := by
  obtain ⟨g,hg,rfl⟩ := e
  revert x
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro x; exact .refl _
  | mul a b _ _ ha hb =>
    intro x
    exact .trans _ _ _ (hb x) (ha (b x))
  | inv a _ ha =>
    intro x
    have h' := ha (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at h'
    exact .symm _ _ h'

theorem lift_path (f : Node → ℤ)
    (h : ∀ p q, Edge p q → Related s (f p) (f q))
    {p q : Node} (e : Conn p q) : Related s (f p) (f q) := by
  induction e with
  | rel a b he => exact h a b he
  | refl a => exact stay _
  | symm _ _ _ ih => exact undo ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact compose ih₁ ih₂

end Kohl.Encoding

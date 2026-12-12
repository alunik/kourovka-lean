import K2180.WitnessMarkers
import K2180.InflationDisplay

/-! The two guard cuts above a marker. The first enlargement keeps entire
witness paths and the universal enlargement supplies admissibility. -/
noncomputable section
namespace K2180.Witness
open Set History Local Arena
open Inflation (Admissible Guards)

def Sides (t : ℤ → ℝ) (R : ℝ) (g : Line) : Prop :=
  ∀ i, (∃ x ∈ Ioo (t i - R) (t i), Admissible g x) ∧
    ∃ x ∈ Ioo (t i) (t i + R), Admissible g x

variable {L L' : Cover} {g : Line}

theorem Moves.cut {d : ℕ} {s : Tuple d} {w : Word d} {a b : ℝ}
    (h : Moves s w (Ioo (a + 1) (b - 1)))
    (e : Guards L' (eval s w) g) : ∃ x ∈ Ioo a b, Admissible g x := by
  obtain ⟨u,v,hu,hv,l,r⟩ := h
  obtain ⟨x,⟨p,q⟩,hx⟩ := e (a+1) (b-1) ⟨u,hu.start,l⟩ ⟨v,hv.start,r⟩
  obtain ⟨m,n⟩ := abs_le.mp (L'.bounded x)
  exact ⟨x,⟨by linarith,by linarith⟩,hx⟩

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r} (M : Transport.Markers P)
  {A : Base.Alphabet} {α : Type} {w : Word A.d} {H R : ℝ} {z y : State A C α}
  {u : P.U.T → Line} {hu : Regular (C := P.U) u} {v : P.V.T → Line}

/-- Choose both cuts for the actual controller assignment. The guards
are computed with the same words and constants as before it was chosen. -/
theorem near (pos : 0 < H) (size : H + 10 ≤ R) (far : R + 5 ≤ (P.k : ℝ))
    (witness : K2179.Barriers.Witnesses (signed z.m.s) w H)
    (above : L.Marks (alter z P.subU u hu).m.s y.m.s)
    (hv : Regular (C := P.V) v)
    (e : Guards L' (eval (alter y P.subV v hv).m.s w) g) : Sides M.t R g := by
  intro i
  have side (a b : ℝ) (lo : M.t i - R ≤ a) (hi : b ≤ M.t i + R)
      (room : H + 10 ≤ b - a) : ∃ x ∈ Ioo a b, Admissible g x := by
    have band : Icc (a + 4) (a + 4 + H) ⊆ Ioo (M.t i - R) (M.t i + R) := by
      rintro x ⟨l,r⟩
      exact ⟨by linarith,by linarith⟩
    have h := protected_moves M i far band (recurrent witness (a+4)) above hv
    apply Moves.cut _ e
    apply h.mono
    intro x hx
    obtain ⟨l,r⟩ := show L.π x ∈ Icc (a+4) (a+4+H) from hx
    obtain ⟨m,n⟩ := abs_le.mp (L.bounded x)
    exact ⟨by linarith,by linarith⟩
  exact ⟨side _ _ le_rfl (by linarith) (by linarith),
    side _ _ (by linarith) le_rfl (by linarith)⟩

#print axioms near
end K2180.Witness

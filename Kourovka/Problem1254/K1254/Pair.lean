import K1254.Group
import K1254.Choose

namespace K1254
noncomputable section
open Classical

def pair (i j : Idx) (a b : W) (l : Idx) : W :=
  if l = i then a else if l = j then b else 0
def tri (i j k : Idx) (a b c : W) (l : Idx) : W :=
  if l = i then a else if l = j then b else if l = k then c else 0
def tilt (r : ℝ) (H : ℝ → ℝ) : W := ⟨r,fun t => H (t+r) - H t⟩

variable {i j k : Idx}
theorem no₃ (t : T Idx) (h : k ∉ t.used) (a b c : W) :
    t.eval (tri i j k a b c) = t.eval (pair i j a b) := by
  apply T.agree
  intro l hl
  have hn : l ≠ k := fun e => h (e ▸ hl)
  simp [tri, pair, hn]

theorem no₂ (t : T Idx) (h : j ∉ t.used) (a b c : W) :
    t.eval (tri i j k a b c) = t.eval (pair i k a c) := by
  apply T.agree
  intro l hl
  have hn : l ≠ j := fun e => h (e ▸ hl)
  simp [tri, pair, hn]

theorem no₁ (t : T Idx) (h : i ∉ t.used) (a b c : W) :
    t.eval (tri i j k a b c) = t.eval (pair j k b c) := by
  apply T.agree
  intro l hl
  have hn : l ≠ i := fun e => h (e ▸ hl)
  simp [tri, pair, hn]
end
end K1254

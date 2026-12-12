import K2180.GenericHistory

/-! The unprogrammed controller has an exact trace at the entrance.
The changes at V are unrestricted outside the protected paths. -/

noncomputable section
namespace K2180.Recursion.Child.Control.Trace

open Arena Local History Set Generic.Fibers

variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w access u v k : Word A.d}

def start (E : Entrance B z w) (t₀ : E.P.U.T) (Y : Chart) (h : E.Covers Y)
    (r : E.P.V.T → Line) (hr : Local.Regular (C := E.P.V) r)
    (D : Control (E.afterV r hr) E.P.subU (E.G.positive w t₀) access u v k)
    (hD : D.B.D = E.G.root) (hF : D.B.F = (Chart.whole E.u).comp E.G.root)
    (hY : D.Y = Y) (hc : D.f.c = E.cells t₀ Y h) (hq : D.B.q = fun _ => 1)
    (hk : eval (E.afterV r hr).m.s (Access.repair access u v k) = 1) : D.Trace w := by
  have : Countable B.α := B.small
  have he : D.B.occurrences = E.ports := by
    rw [Normal.occurrences,hD,hF]
    rfl
  have hq' : E.G.fibers.alongSite w (Base.extra A) E.G.sites D.B.q = (fun _ => 1) := by
    rw [hq]
    funext i
    simp [alongSite]
  refine ⟨E.G.I,E.G.countable.to_subtype,E.G.fibers,E.G.S,E.G.sites,E.G.li,
    (E.afterV r hr).m.s,rfl,?_,?_,?_,E.safe.distinct,E.G.binary,E.G.cost_eq,
    E.afterV_along r hr,?_,?_⟩
  · simp [hk]
  · rw [he]
    exact E.correspondence
  · rw [hc,hY]
    exact E.target_cells t₀ Y h
  · rw [hq']
    exact E.afterV_along r hr
  · rw [hk,hq']
    intro i x
    simp only [pow,one_zpow]
    rfl

#print axioms start
end K2180.Recursion.Child.Control.Trace

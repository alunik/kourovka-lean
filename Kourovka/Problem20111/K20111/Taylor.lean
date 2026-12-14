import K20111.Basic
import K20111.TaylorSubst

/-! Commutator symbols for composition with the left factor applied last. -/

noncomputable section
open MvPowerSeries
namespace K20111

variable {d e : ℕ} {g h : G} {v w : V}

private theorem symbol.disp_order (hg : symbol d g v) : Deep d (g.val-X) := by
  simpa only [sub_add_cancel, disp] using (hg.2.mono (Nat.le_succ _)).add hg.1

private theorem symbol.swap (hg : symbol d g v) (hh : symbol e h w)
    (hd : 2 ≤ d) (he : 2 ≤ e) (i : Bool) :
    O (d+e) ((h*g) i - (g*h) i - bracket v w i) := by
  have a := subst_taylor_symbol g.deep hg.disp_order hg.2 (hh.1 i) (hh.2 i) he hd
  have b := subst_taylor_symbol h.deep hh.disp_order hh.2 (hg.1 i) (hg.2 i) hd he
  rw [Nat.add_comm e d] at a
  simp only [Pi.sub_apply, disp, subst_sub g.hasSubst, subst_sub h.hasSubst,
    subst_X g.hasSubst, subst_X h.hasSubst] at a b
  rw [G.mul_apply, G.mul_apply, bracket]
  convert a.sub b using 1
  ring

/-- Composition on the right by the inverse preserves the first possible term
of the difference between the two products. -/
theorem symbol.cmt_of_right_inv (hg : symbol d g v) (hh : symbol e h w)
    (hd : 2 ≤ d) (he : 2 ≤ e) (t : G) (ht : g*h*t = 1) :
    symbol (d+e-1) (h*g*t) (bracket v w) := by
  have hb : Deep (d+e-1) (bracket v w) := fun i =>
    ((hg.1.directional (hh.1 i)).mono (by omega)).sub
      ((hh.1.directional (hg.1 i)).mono (by omega))
  refine ⟨hb, ?_⟩
  intro i
  have E := (hg.swap hh hd he i).subst t.deep
  have B := (hb i).subst_disp (g := t) (e := 2) t.tangent le_rfl
  rw [subst_sub t.hasSubst, subst_sub t.hasSubst, ← G.mul_apply, ← G.mul_apply,
    ht, G.one_apply] at E
  rw [Pi.sub_apply, disp, Pi.sub_apply]
  rw [show d+e-1+1 = d+e by omega]
  convert E.add (B.mono (show d+e ≤ d+e-1+2-1 by omega)) using 1
  ring

theorem symbol.cmt (hg : symbol d g v) (hh : symbol e h w)
    (hd : 2 ≤ d) (he : 2 ≤ e) :
    symbol (d+e-1) (Cmt g h) (bracket v w) :=
  hg.cmt_of_right_inv hh hd he (g*h)⁻¹ (mul_inv_cancel _)

end K20111

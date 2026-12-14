import K20111.Basic
import Mathlib.Tactic.Group

noncomputable section
open MvPowerSeries
namespace K20111

variable {d e : ℕ} {g h a b : G} {v w : V}

theorem level.mono (hg : level d g) (hle : e ≤ d) : level e g := Deep.mono hg hle
theorem symbol.level (hg : symbol d g v) : level d g := by
  simpa [K20111.level] using (hg.2.mono (Nat.le_succ d)).add hg.1
theorem level.symbol (hg : level d g) : symbol d g (disp g) :=
  ⟨hg, by simp only [sub_self]; exact Deep.zero _⟩

theorem symbol.make (hv : Deep d v) (hd : 2 ≤ d) :
    symbol d (K20111.make v (hv.mono hd)) v :=
  ⟨hv, by rw [disp_make, sub_self]; exact Deep.zero _⟩
theorem level.one (d : ℕ) : level d (1 : G) := by
  change Deep d ((X:V)-X)
  rw [sub_self]; exact Deep.zero _
theorem level.inv (hg : level d g) (_hd : 2 ≤ d) : level d g⁻¹ := by
  have t := (level_div_iff (d := d) (g := 1) (h := g)).mpr (Deep.symm (v := g.val) (w := X) hg)
  simpa using t

theorem symbol.mul (hg : symbol d g v) (hh : symbol d h w) (_hd : 2 ≤ d) :
    symbol d (g*h) (v+w) := by
  refine ⟨hg.1.add hh.1, fun i => ?_⟩
  have hv := ((hg.1 i).subst_disp (g := h) (e := 2) h.tangent le_rfl).mono
    (show d+1 ≤ d+2-1 by omega)
  have t := (hg.2 i).subst h.deep
  simp only [Pi.sub_apply, disp, subst_sub h.hasSubst, subst_X h.hasSubst] at t
  have r := hh.2 i
  simp only [disp, Pi.sub_apply] at r
  simp only [Pi.sub_apply, Pi.add_apply, disp, G.mul_apply]
  convert (t.add hv).add r using 1
  ring

theorem level.mul (hg : level d g) (hh : level d h) (hd : 2 ≤ d) : level d (g*h) :=
  (hg.symbol.mul hh.symbol hd).level

theorem symbol.conj (hg : symbol d g v) (a : G) (hd : 2 ≤ d) :
    symbol d (a*g*a⁻¹) v := by
  refine ⟨hg.1, fun i => ?_⟩
  have t := (((a.tangent i).subst_disp hg.level hd).mono (show d+1 ≤ 2+d-1 by omega)).add (hg.2 i)
  simp only [Pi.sub_apply, disp, subst_sub g.hasSubst, subst_X g.hasSubst] at t
  have s : O (d+1) ((a*g) i - a i - v i) := by
    rw [G.mul_apply]; convert t using 1; ring
  have r := s.subst (G.deep a⁻¹)
  rw [subst_sub (G.hasSubst a⁻¹), subst_sub (G.hasSubst a⁻¹), ← G.mul_apply,
    ← G.mul_apply, mul_inv_cancel, G.one_apply] at r
  have hv := ((hg.1 i).subst_disp (g := a⁻¹) (e := 2) (deep_disp _) le_rfl).mono
    (show d+1 ≤ d+2-1 by omega)
  simpa only [sub_add_sub_cancel, disp, Pi.sub_apply] using (r.add hv)

theorem level.conj (hg : level d g) (a : G) (hd : 2 ≤ d) : level d (a*g*a⁻¹) :=
  (hg.symbol.conj a hd).level

theorem level.diff_mul (hga : level d (g*a⁻¹)) (hhb : level d (h*b⁻¹)) (hd : 2 ≤ d) :
    level d (g*h*(a*b)⁻¹) := by
  rw [show g*h*(a*b)⁻¹ = g*(h*b⁻¹)*g⁻¹ * (g*a⁻¹) by group]
  exact (hhb.conj g hd).mul hga hd

theorem level.diff_inv (hga : level d (g*a⁻¹)) (hd : 2 ≤ d) :
    level d (g⁻¹*(a⁻¹)⁻¹) := by
  rw [show g⁻¹*(a⁻¹)⁻¹ = g⁻¹*(g*a⁻¹)⁻¹*(g⁻¹)⁻¹ by group]
  exact (hga.inv hd).conj _ hd

theorem level.refl (g : G) (d : ℕ) : level d (g*g⁻¹) := by
  rw [mul_inv_cancel]; exact level.one _

end K20111

import K20111.Order

noncomputable section
open MvPowerSeries
namespace K20111

structure G where
  val : V
  tangent : Deep 2 (val - X)

instance : CoeFun G (fun _ => V) := ⟨G.val⟩
def disp (g : G) : V := g.val - X
def level (d : ℕ) (g : G) := Deep d (disp g)
def symbol (d : ℕ) (g : G) (v : V) := Deep d v ∧ Deep (d+1) (disp g - v)
def make (v : V) (h : Deep 2 v) : G := ⟨X + v, by simpa using h⟩
theorem disp_make (v : V) (h : Deep 2 v) : disp (make v h) = v := by simp [disp, make]
theorem deep_disp (g : G) : Deep 2 (disp g) := g.tangent
theorem G.deep (g : G) : Deep 1 g.val := by
  have hx : Deep 1 (X : V) := fun i => O.X i
  simpa using (g.tangent.mono (show 1 ≤ 2 by decide)).add hx
theorem G.hasSubst (g : G) : HasSubst g.val := g.deep.hs

theorem G.ext {g h : G} (he : g.val = h.val) : g = h := by
  cases g; cases h; congr
@[ext] theorem G.ext_apply {g h : G} (he : ∀ i, g i = h i) : g = h :=
  G.ext (funext he)
theorem G.decomp (g : G) (i : Bool) : g i = X i + disp g i := by
  simp [disp]

instance : Mul G where
  mul g h := ⟨fun i => subst h.val (g i), by
    intro i
    have t := (((g.tangent i).subst h.deep).add (h.tangent i))
    change O 2 (subst h.val (g i - X i) + (h i - X i)) at t
    rw [subst_sub h.hasSubst, subst_X h.hasSubst, sub_add_sub_cancel] at t
    exact t⟩
instance : One G := ⟨⟨X, by simpa using Deep.zero 2⟩⟩
theorem G.mul_apply (g h : G) (i : Bool) : (g*h) i = subst h.val (g i) := rfl
@[simp] theorem G.one_apply (i : Bool) : (1:G) i = X i := rfl
instance : Monoid G where
  one_mul h := G.ext_apply fun i => subst_X h.hasSubst i
  mul_one g := G.ext_apply fun i => by
    change subst (X : V) (g i) = g i
    rw [subst_self]; rfl
  mul_assoc a b c := G.ext_apply fun i =>
    subst_comp_subst_apply b.hasSubst c.hasSubst (a i)
end K20111

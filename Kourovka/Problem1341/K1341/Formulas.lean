import K1341.Language
import K1341.Interpret

namespace K1341

/-! At depth zero the free variables are a,b,c₀,...,c₄ in that order.
Newly quantified variables shift these positions to the right. -/
def Tm.shift : Tm → Tm
  | .var i => .var (i + 1)
  | .one => .one
  | .mul x y => .mul x.shift y.shift
  | .inv x => .inv x.shift
  | .pow x n => .pow x.shift n

variable {G : Type} [Group G]
theorem Tm.val_shift (t : Tm) (v : ℕ → G) (x : G) :
    t.shift.val (push x v) = t.val v := by
  induction t <;> simp_all [Tm.shift, Tm.val, push]

def nonsq (t : Tm) : Fm :=
  .neg (.ex (.eq (.pow (.var 0) 2) t.shift))

def markF (w : Tm) : Fm :=
  .ex (.conj (.eq (.mul (.var 0) w.shift) (.mul w.shift (.var 0)))
    (.conj (nonsq (.var 0)) (nonsq (.mul w.shift (.var 0)))))

def markedF (b c t : Tm) : Fm :=
  markF (.mul (.mul (.mul b t) c) (.inv t))

def domF (k : ℕ) (x : Tm) : Fm :=
  .conj (.eq (.mul x (.var k)) (.mul (.var k) x))
    (markedF (.var (k+1)) (.var (k+2)) x)

def relF (k i : ℕ) (x y z : Tm) : Fm :=
  markedF (.var (k+1)) (.var (k+3+i)) (.mul (.mul x (.pow y 2)) (.pow z 4))

def boundF (k : ℕ) (p : Fm) : Fm :=
  .all (.imp (domF (k+1) (.var 0)) p)

theorem sat_nonsq (t : Tm) (v : ℕ → G) :
    (nonsq t).sat v ↔ ¬∃ x : G, x ^ 2 = t.val v := by
  simp only [nonsq, Fm.sat, Tm.val, Tm.val_shift, push]

theorem sat_mark (t : Tm) (v : ℕ → G) :
    (markF t).sat v ↔ Mark (t.val v) := by
  simp only [markF, Mark, Fm.sat, sat_nonsq, Tm.val, Tm.val_shift, push]

theorem sat_dom (k : ℕ) (x : Tm) (v : ℕ → G) :
    (domF k x).sat v ↔ Domain (v k) (v (k+1)) (v (k+2)) (x.val v) := by
  simp only [domF, markedF, Fm.sat, sat_mark, Tm.val, Domain]

theorem sat_rel (k i : ℕ) (x y z : Tm) (v : ℕ → G) :
    (relF k i x y z).sat v ↔ Rel (v (k+1)) (v (k+3+i)) (x.val v) (y.val v) (z.val v) := by
  simp only [relF, markedF, sat_mark, Tm.val, Rel]

theorem sat_bound (k : ℕ) (p : Fm) (v : ℕ → G) :
    (boundF k p).sat v ↔ ∀ x : G, Domain (v k) (v (k+1)) (v (k+2)) x → p.sat (push x v) := by
  simp only [boundF, Fm.sat, sat_dom, Tm.val, push]

end K1341

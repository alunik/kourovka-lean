import K2180.Entrance
import K2180.GenericPersistent
import K2180.RecursionPrepare

/-! The common correction chart family and the protected input data
after programming an arbitrary controller at the remote family. -/

noncomputable section
namespace K2180.Arena.Entrance
open Set History Local Ports Generic Generic.Fibers

variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w)

abbrev size := D.H + D.R + 4
def Covers (Y : Recursion.Chart) : Prop := Icc (-D.size) D.size ⊆ range Y

variable (t₀ : D.P.U.T) (Y : Recursion.Chart) (h : D.Covers Y)
include h in
lemma inside_cell (i : D.G.positive w t₀) : range (D.G.piece w t₀ i) ⊆ range Y := by
  rintro _ ⟨x,rfl⟩
  exact h (abs_le.mp (D.bound t₀ i x))

def cells (i : D.G.positive w t₀) : Recursion.Chart :=
  Y.relative (D.G.piece w t₀ i) (D.inside_cell t₀ Y h i)

lemma cells_on (i : D.G.positive w t₀) (x : ℝ) :
    Y (D.cells t₀ Y h i x) = D.G.piece w t₀ i x :=
  Y.relative_on _ _ _

theorem cells_sep : Recursion.Separated (D.cells t₀ Y h) := by
  intro i j x y e
  have he := congrArg Y e
  rw [D.cells_on,D.cells_on] at he
  exact D.G.piece_sep w t₀ he

def targets (t : D.P.U.T) := (pose t).comp Y

theorem target_cells :
    D.G.fibers.Target w (Base.extra A) D.G.sites D.G.li (D.targets Y)
      (fun _ => D.cells t₀ Y h) := by
  intro t
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (D.copied t₀ t).le (mem_range_self i)
    refine ⟨j,chart_same (funext fun x => ?_)⟩
    change D.G.box j.val x = K2179.Localized.chart t (Y (D.cells t₀ Y h i x))
    rw [D.cells_on,← hj,D.G.piece_eq]
  · rintro ⟨i,rfl⟩
    let j : D.G.positive w t := i
    obtain ⟨k,hk⟩ := (D.copied t₀ t).ge (mem_range_self j)
    refine ⟨k,chart_same (funext fun x => ?_)⟩
    change K2179.Localized.chart t (Y (D.cells t₀ Y h k x)) = D.G.box j.val x
    rw [D.cells_on,hk,D.G.piece_eq]

abbrev afterV (v : D.P.V.T → Line) (hv : Local.Regular (C := D.P.V) v) :=
  alter D.y D.P.subV v hv

variable (v : D.P.V.T → Line) (hv : Local.Regular (C := D.P.V) v)

lemma afterV_mem : D.afterV v hv ∈ B.states := inside B D.hy _ _ hv

lemma afterV_tuple : (D.afterV v hv).m.s = replace D.G.lift (Base.extra A)
    (Pattern.ports D.P.V D.y.a D.y.b) (restrict D.P.subV D.y.value) v := by
  rw [afterV,alter_tuple,D.letters]
  rfl

lemma afterV_ref : (D.afterV v hv).m.s (Base.ref A) = D.y.m.s (Base.ref A) := by
  rw [afterV,alter_tuple,Function.update_of_ne (Base.different A).symm]

lemma afterV_U : restrict D.P.subU (D.afterV v hv).value = (fun _ => D.u) :=
  (put_elsewhere D.P.subV D.P.subU D.disjoint.symm D.y.value v).trans D.constU

lemma afterV_V : restrict D.P.subV (D.afterV v hv).value = v :=
  put_selected D.P.subV D.y.value v

abbrev ports := Pattern.ports D.P.U (fragment D.y.a D.G.root)
  (fragment D.y.b ((Recursion.Chart.whole D.u).comp D.G.root))

lemma afterV_carries :
    Carries D.ports ((D.afterV v hv).m.s (Base.extra A)) (fun _ => 1) := by
  have e := selected (D.afterV v hv) D.P.subU
  rw [D.afterV_U] at e
  exact carries_fragment e D.G.root

lemma afterV_along :
    D.G.fibers.Along (D.afterV v hv).m.s w (D.G.fibers.region w (Base.extra A) D.G.S)
      D.G.li (fun _ => 1) := by
  rw [D.afterV_tuple]
  apply D.G.coherent.along_one.away (D.safe.away D.safe.far)
  rw [← D.letters]
  exact selected _ _

end K2180.Arena.Entrance

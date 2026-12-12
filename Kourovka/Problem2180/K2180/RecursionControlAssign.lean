import K2180.RecursionControlLift
import K2180.RecursionControlStart

/-! Programming all terminals at once and subsequently changing only the
free terminal, with the exact global ratio at each change. -/
namespace K2180.Recursion.Child.Control
open Local Arena History Set
noncomputable section

variable {A : Base.Alphabet} {U C : Sites} {α κ : Type} {z z' : State A C α}
    {s : U.T ⊆ C.T} {w u v k : Word A.d}
    (D : Control z s κ w u v k)

def normal (p : U.T → Term → Line) (hp : Regular (C := U) p) :
    Normal (D.next p hp) s (ℕ × κ) where
  D := D.B.D
  F := D.B.F
  e := D.B.e
  ℓ := D.B.ℓ
  setup := D.B.setup
  q i := (D.terminal p i).q
  r i := p i none
  regular := hp.map (fun x => x none)
  acts i x := by
    change restrict s (put s z.value (D.program p)) i (D.B.D x) = _
    rw [put_selected,D.program_on]
  sol i := by
    rw [D.track.free i]
    exact (free_solution ((D.ctrl.good i).terminal_change (p i)).stores.toSolution none).reindex
      (D.track.calls i).le

theorem normal_tracks (p : U.T → Term → Line) (hp : Regular (C := U) p) :
    (D.normal p hp).Tracks (D.terminal p) (fun _ => none) :=
  ⟨fun i => (D.ctrl.good i).terminal_change _,D.track.calls,D.track.free,fun _ => rfl,fun _ => rfl⟩

theorem revised_reads {p : U.T → Term → Line} {B : Normal z' s (ℕ × κ)}
    (h : B.Tracks (D.terminal p) (fun _ => none))
    (hi : D.B.input = B.input) (ho : D.B.output = B.output)
    (hw : z'.read w) :
    Access.Reads (eval z'.m.s w) D.B.input D.B.output (fun i => (D.terminal p i).q) := by
  rw [hi,ho]
  intro i x
  refine (B.access_on hw i x).trans ?_
  exact congrArg (B.output i) (congrArg (fun g : Line => g x) (h.param i))

def rebuilt (p : U.T → Term → Line) (hp : Regular (C := U) p)
    (B : Normal z' s (ℕ × κ)) (h : B.Tracks (D.terminal p) (fun _ => none))
    (hi : D.B.input = B.input) (ho : D.B.output = B.output)
    (hw : z'.read w) (hu : eval z'.m.s u = eval z.m.s u) (hk : eval z'.m.s k = eval z.m.s k) :
    Control z' s κ w u v k where
  B := B
  f := D.f
  a := D.terminal p
  common := D.common
  track := h
  regular := hp
  Y := D.Y
  ctrl := by
    have ht := (D.ctrl.revise p (D.revised_reads h hi ho hw) (eval z.m.s v)).1
    rw [hi,ho,← hu,← hk] at ht
    exact ht

def assign (p : U.T → Term → Line) (hp : Regular (C := U) p)
    (hw : (D.next p hp).read w)
    (hu : eval (D.next p hp).m.s u = eval z.m.s u)
    (hk : eval (D.next p hp).m.s k = eval z.m.s k) :
    Control (D.next p hp) s κ w u v k :=
  D.rebuilt p hp (D.normal p hp) (D.normal_tracks p hp) rfl rfl hw hu hk

def freeEntries (r : U.T → Line) : U.T → Term → Line :=
  Normal.entries D.a (fun _ => none) r

theorem free_regular {r : U.T → Line} (hr : Regular (C := U) r) :
    Regular (C := U) (D.freeEntries r) :=
  D.regular.zip hr (fun p v => setOne p none v)

def freeAssign (r : U.T → Line) (hr : Regular (C := U) r)
    (hw : (D.B.binding.next r hr).read w)
    (hu : eval (D.B.binding.next r hr).m.s u = eval z.m.s u)
    (hk : eval (D.B.binding.next r hr).m.s k = eval z.m.s k) :
    Control (D.B.binding.next r hr) s κ w u v k :=
  D.rebuilt (D.freeEntries r) (D.free_regular hr) (D.B.assign r hr)
    (D.track.assign r hr) rfl rfl hw hu hk

theorem rewrite {p : U.T → Term → Line}
    (hw : Access.Reads (eval z'.m.s w) D.B.input D.B.output (fun i => (D.terminal p i).q))
    (hu : eval z'.m.s u = eval z.m.s u)
    (hv : eval z'.m.s v = eval z.m.s v)
    (hk : eval z'.m.s k = eval z.m.s k) :
    eval z'.m.s (Access.repair w u v k) =
      paste D.ctrl.targets (fun i => paste D.f.sep
        (fun _ => (D.terminal p i).q * (D.a i).q⁻¹)) * eval z.m.s (Access.repair w u v k) := by
  have hr := (D.ctrl.revise p hw (eval z.m.s v)).2
  rw [← mul_inv_eq_iff_eq_mul,Access.eval_repair,Access.eval_repair,hu,hv,hk,hr]
  apply congrArg (paste D.ctrl.targets)
  funext i
  rw [Access.ratio]
  exact congrArg (fun f : Frame κ Term => paste f.sep
    (fun _ => (D.terminal p i).q * (D.a i).q⁻¹)) (D.common i)

theorem assign_eval (p : U.T → Term → Line) (hp : Regular (C := U) p)
    (hw : (D.next p hp).read w)
    (hu : eval (D.next p hp).m.s u = eval z.m.s u)
    (hv : eval (D.next p hp).m.s v = eval z.m.s v)
    (hk : eval (D.next p hp).m.s k = eval z.m.s k) :
    eval (D.next p hp).m.s (Access.repair w u v k) =
      paste D.ctrl.targets (fun i => paste D.f.sep
        (fun _ => ((D.assign p hp hw hu hk).a i).q * (D.a i).q⁻¹)) *
        eval z.m.s (Access.repair w u v k) :=
  D.rewrite (p := p) (z' := D.next p hp)
    (D.revised_reads (D.normal_tracks p hp) rfl rfl hw) hu hv hk

theorem free_eval (r : U.T → Line) (hr : Regular (C := U) r)
    (hw : (D.B.binding.next r hr).read w)
    (hu : eval (D.B.binding.next r hr).m.s u = eval z.m.s u)
    (hv : eval (D.B.binding.next r hr).m.s v = eval z.m.s v)
    (hk : eval (D.B.binding.next r hr).m.s k = eval z.m.s k) :
    eval (D.B.binding.next r hr).m.s (Access.repair w u v k) =
      paste D.ctrl.targets (fun i => paste D.f.sep
        (fun _ => ((D.freeAssign r hr hw hu hk).a i).q * (D.a i).q⁻¹)) *
        eval z.m.s (Access.repair w u v k) :=
  D.rewrite (p := D.freeEntries r) (z' := D.B.binding.next r hr)
    (D.revised_reads (p := D.freeEntries r) (D.track.assign r hr) rfl rfl hw) hu hv hk

#print axioms assign_eval
#print axioms free_eval
end
end K2180.Recursion.Child.Control

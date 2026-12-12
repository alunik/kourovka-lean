import K2180.RecursionStage
import K2180.RecursionPrepare

/-! A common physical frame for the free terminal and the three fixed
terminals. All left ratios refer to the actual lifted baseline. -/
namespace K2180.Recursion.Child
open Local Arena History Set
noncomputable section

abbrev Term := Option (Fin 3)

def number : Term → ℕ
  | none => 0
  | some i => i.val + 1

theorem number_inj : Function.Injective number := by
  rintro (_|i) (_|j) h <;> simp [number] at h ⊢
  exact Fin.ext h

variable {κ : Type} {c : κ → Chart}

def frame (hc : Separated c) : Frame κ Term := pack hc number number_inj

theorem frame_shift (hc : Separated c) : (frame hc).S = shift inner := rfl
theorem frame_strip (hc : Separated c) : (frame hc).b = inner.comp small := rfl
theorem frame_free (hc : Separated c) : (frame hc).t none = spare 0 := rfl
theorem frame_fixed (hc : Separated c) (i : Fin 3) :
    (frame hc).t (some i) = spare (i.val + 1) := rfl

variable {A : Base.Alphabet} {U C : Sites} {α : Type} {z : State A C α}
    {s : U.T ⊆ C.T} {w u v k : Word A.d}

def position (U : Sites) (Y : Chart) (p : U.T) := (pose p).comp Y

structure Control (z : State A C α) (s : U.T ⊆ C.T) (κ : Type)
    (w u v k : Word A.d) where
  B : Normal z s (ℕ × κ)
  Y : Chart
  f : Frame κ Term
  a : U.T → Record κ Term
  common : ∀ i, (a i).f = f
  track : B.Tracks a (fun _ => none)
  regular : Regular (C := U) (fun i => (a i).p)
  ctrl : Access.Controller B.input B.output (position U Y) a
    (eval z.m.s w) (eval z.m.s u) (eval z.m.s k)

namespace Control
variable (D : Control z s κ w u v k)

theorem calls (i : U.T) : range D.B.e = range D.f.E := by
  rw [D.track.calls i,D.common i]

theorem free (i : U.T) : D.B.ℓ = D.f.t none := by
  rw [D.track.free i,D.common i]

theorem acts (i : U.T) (x : ℝ) :
    restrict s z.value i (D.B.D x) = D.B.F ((D.a i).q x) := by
  rw [D.B.acts,D.track.param]

theorem read : Access.Reads (eval z.m.s w) D.B.input D.B.output (fun i => (D.a i).q) :=
  D.ctrl.reads

theorem copy (i : U.T) (j : κ) (x : ℝ) :
    (D.a i).M (D.f.c j x) = D.f.c j ((D.a i).q x) := by
  rw [← D.common i]
  exact (D.ctrl.good i).copy j x

theorem shift_eval : eval z.m.s u = paste D.ctrl.ins (fun _ => D.f.S) := by
  refine (D.ctrl.shift.eq D.ctrl.ins).trans ?_
  exact congrArg (paste D.ctrl.ins) (funext (fun i => congrArg Frame.S (D.common i)))

theorem strip_eval (i : U.T) (x : ℝ) :
    eval z.m.s k (position U D.Y i x) = D.B.output i (D.f.b x) := by
  rw [D.ctrl.strips,D.common i]

def terminal (p : U.T → Term → Line) (i : U.T) := (D.a i).assign (p i)

def ratio (p : U.T → Term → Line) (i : U.T) := D.f.ratio (D.a i).p (p i)

theorem ratio_eq (p : U.T → Term → Line) (i : U.T) :
    (D.terminal p i).q * (D.a i).q⁻¹ = D.ratio p i := by
  simp only [terminal,Record.assign,change,mul_inv_cancel_right,ratio,Frame.ratio,D.common]

def program (p : U.T → Term → Line) (i : U.T) : Line :=
  D.B.F.put (D.ratio p i) * restrict s z.value i

theorem program_regular {p : U.T → Term → Line} (hp : Regular (C := U) p) :
    Regular (C := U) (D.program p) := by
  have hr : Regular (C := U) (restrict s z.value) := by
    obtain ⟨m,h⟩ := z.regular
    exact ⟨m,fun i j e => h ⟨i,s i.property⟩ ⟨j,s j.property⟩ e⟩
  exact ((D.regular.zip hp D.f.ratio).map D.B.F.put).zip hr (· * ·)

def next (p : U.T → Term → Line) (hp : Regular (C := U) p) :=
  alter z s (D.program p) (D.program_regular hp)

theorem program_on (p : U.T → Term → Line) (i : U.T) (x : ℝ) :
    D.program p i (D.B.D x) = D.B.F ((D.terminal p i).q x) := by
  change D.B.F.put (D.ratio p i) (restrict s z.value i (D.B.D x)) = _
  rw [D.acts,Chart.put_on,← D.ratio_eq]
  change D.B.F ((D.terminal p i).q ((D.a i).q.symm ((D.a i).q x))) = _
  rw [OrderIso.symm_apply_apply]

theorem program_eq (p : U.T → Term → Line) (i : U.T) :
    D.program p i =
      D.B.F.put ((D.terminal p i).q * (D.a i).q⁻¹) * restrict s z.value i := by
  rw [D.ratio_eq]
  rfl

end Control
end
end K2180.Recursion.Child

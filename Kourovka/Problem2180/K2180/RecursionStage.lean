import K2180.RecursionSites

/-! Closure of the selected child family under the parent operation.
The working invariant is indexed by old states and their storage data.
The required read, equality of assignments, and lifting laws are proved
for the actual child states. -/
namespace K2180.Recursion.Child
open Local Arena History Assembly Set
open K2179.Localized (Site chart)
noncomputable section

variable {A : Base.Alphabet} {C U : Sites} {α δ : Type} {u v : Word A.d}
  {z z' : State A C α} {s : U.T ⊆ C.T} {L : Cover}

namespace Normal

structure Transports (B : Normal z s δ) (u v : Word A.d) : Prop where
  incoming : ∀ p : U.T, ∀ x, eval z.m.s u (chart p (z.port x)) = B.input p (B.ℓ x)
  outgoing : ∀ p : U.T, ∀ x, eval z.m.s v (chart p (z.port x)) = B.output p (B.ℓ x)

variable {B : Normal z s δ} {B' : Normal z' s δ}

theorem Transports.enlarge (h : B.Transports u v) (e : Above B B' L) :
    B'.Transports u v where
  incoming p := by
    have hm := L.comp (pose_map L p) e.old.macro_map
    exact Enlargement.agree (L.comp (e.old.marks.eval_map u) hm)
      (L.comp (e.input p) e.free) (h.incoming p)
  outgoing p := by
    have hm := L.comp (pose_map L p) e.old.macro_map
    exact Enlargement.agree (L.comp (e.old.marks.eval_map v) hm)
      (L.comp (e.output p) e.free) (h.outgoing p)

theorem Transports.assign (h : B.Transports u v) (r : U.T → Line) (hr : Regular (C := U) r)
    (hu : eval (B.binding.next r hr).m.s u = eval z.m.s u)
    (hv : eval (B.binding.next r hr).m.s v = eval z.m.s v) :
    (B.assign r hr).Transports u v where
  incoming p x := by rw [hu]; exact h.incoming p x
  outgoing p x := by rw [hv]; exact h.outgoing p x

theorem Transports.read {w : Word A.d} (h : B.Transports u v) (hw : z.read w) :
    B.child.read (Access.exposeWord w u v) := B.read_child hw h.incoming h.outgoing

end Normal

def combine (G H : Register) : Register where
  charts := G.charts ∪ H.charts
  lines := G.lines ∪ H.lines
  small := G.small.union H.small
  few := G.few.union H.few

theorem combined {G H : Register} (h : (combine G H).Lifted L) :
    G.Lifted L ∧ H.Lifted L :=
  ⟨⟨fun i hi => h.1 i (Or.inl hi),fun i hi => h.2 i (Or.inl hi)⟩,
   ⟨fun i hi => h.1 i (Or.inr hi),fun i hi => h.2 i (Or.inr hi)⟩⟩

variable {G : Stage A} {sub : U.T ⊆ G.C.T}

/-- The parent state is already allowed to enlarge and to change any
regular profile. These conditions concern only the extra information
stored at the current step. -/
structure Family (G : Stage A) (sub : U.T ⊆ G.C.T) (δ : Type) (u v : Word A.d) where
  P : ∀ z : State A G.C G.α, Normal z sub δ → Prop
  initial : ∃ z ∈ G.states, ∃ B : Normal z sub δ, B.Transports u v ∧ P z B
  step : ∀ z ∈ G.states, ∀ B : Normal z sub δ, B.Transports u v → P z B →
    ∀ (r : U.T → Line) (hr : Regular (C := U) r),
      eval (B.binding.next r hr).m.s u = eval z.m.s u ∧
      eval (B.binding.next r hr).m.s v = eval z.m.s v ∧
      P (B.binding.next r hr) (B.assign r hr)
  extend : ∀ z ∈ G.states, ∀ B : Normal z sub δ, B.Transports u v → P z B →
    ∃ H : Register, ∀ (L : Cover), H.Lifted L →
      ∀ y ∈ G.states, ∀ B' : Normal y sub δ, Normal.Above B B' L → P y B'

namespace Family
variable (F : Family G sub δ u v)

def states : Set (State A U (G.α × List δ)) :=
  {y | ∃ z ∈ G.states, ∃ B : Normal z sub δ, B.Transports u v ∧ F.P z B ∧ y = B.child}

theorem live : F.states.Nonempty := by
  obtain ⟨z,hz,B,h,p⟩ := F.initial
  exact ⟨B.child,z,hz,B,h,p,rfl⟩

theorem reads (y : State A U (G.α × List δ)) (hy : y ∈ F.states) :
    y.read (Access.exposeWord G.access u v) := by
  obtain ⟨z,hz,B,h,_,rfl⟩ := hy
  exact h.read (G.reads z hz)

theorem choose (y : State A U (G.α × List δ)) (hy : y ∈ F.states)
    (r : U.T → Line) (hr : Regular (C := U) r) : y.change r hr ∈ F.states := by
  obtain ⟨z,hz,B,h,p,rfl⟩ := hy
  obtain ⟨hu,hv,k⟩ := F.step z hz B h p r hr
  exact ⟨B.binding.next r hr,B.binding.stage hz r hr,B.assign r hr,
    h.assign r hr hu hv,k,B.change_child r hr⟩

theorem lifts [Countable δ] (y : State A U (G.α × List δ)) (hy : y ∈ F.states) :
    ∃ K : Register, ∀ L : Cover, K.Lifted L →
      ∃ y' ∈ F.states, State.Above L y y' := by
  obtain ⟨z,hz,B,h,p,rfl⟩ := hy
  obtain ⟨R,hr⟩ := G.lifts z hz
  obtain ⟨H,hh⟩ := F.extend z hz B h p
  refine ⟨combine R (combine B.reserve H),?_⟩
  intro L hl
  obtain ⟨a,b⟩ := combined hl
  obtain ⟨c,d⟩ := combined b
  obtain ⟨z',hz',e⟩ := hr L a
  obtain ⟨B',f⟩ := B.enlarge e c
  exact ⟨B'.child,⟨z',hz',B',h.enlarge f,hh L d z' hz' B' f,rfl⟩,f.child⟩

variable [Countable δ]

def stage : Stage A where
  C := U
  α := G.α × List δ
  small := by let _ := G.small; infer_instance
  access := Access.exposeWord G.access u v
  states := F.states
  live := F.live
  reads := F.reads
  choose := F.choose
  lifts := F.lifts

theorem sub_tuples : F.stage.tuples ⊆ G.tuples := by
  rintro _ ⟨y,hy,rfl⟩
  change y ∈ F.states at hy
  obtain ⟨z,hz,B,_,_,rfl⟩ := hy
  exact ⟨z,hz,rfl⟩

/-- The path argument can be supplied entirely at parent markings. -/
def placement (w k c : Word A.d) (root : Tuple A.d) (h₀ : Line)
    (fixed : h₀ = eval root c * root (Base.ref A) * (eval root c)⁻¹)
    (acted : eval root w = eval root k * h₀ * (eval root k)⁻¹)
    (path : ∀ z ∈ G.states, ∀ B : Normal z sub δ,
      B.Transports u v → F.P z B → Keeps (Base.ref A) ⟨w,k,c⟩ root z.m.s) :
    Placement G.tuples F.stage.tuples (Base.ref A) w where
  root := root
  repair := k
  chart := c
  h₀ := h₀
  sub := F.sub_tuples
  fixed := fixed
  acted := acted
  path := by
    rintro _ ⟨y,hy,rfl⟩
    change y ∈ F.states at hy
    obtain ⟨z,hz,B,h,p,rfl⟩ := hy
    exact path z hz B h p

#print axioms stage
#print axioms placement
end Family
end
end K2180.Recursion.Child

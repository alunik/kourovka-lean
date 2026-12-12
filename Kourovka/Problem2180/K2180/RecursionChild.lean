import K2180.RecursionMatch
import K2180.RecursionTerminal
import K2180.Restrict

/-!
# The selected child and its changes as actual old assignments
-/
namespace K2180.Recursion.Child
open Local Arena History Ports Set
noncomputable section

variable {A : Base.Alphabet} {C U : Sites} {α δ : Type}

def nested (a : Pattern α) {d : δ → Chart} (hd : Separated d) : Pattern (α × δ) where
  c k := (a.c k.1).comp (d k.2)
  sep := by
    rintro ⟨i,j⟩ ⟨k,l⟩ x y h
    change a.c i (d j x) = a.c k (d l y) at h
    obtain rfl := a.sep h
    exact Prod.ext rfl (hd ((a.c i).inj h))
  inside := fun _ _ => a.inside _ _

/-- All open occurrences of the new parameter inside the selected old
parameters, measured in the same coordinates at every selected site. -/
structure Binding (z : State A C α) (s : U.T ⊆ C.T) (δ : Type) where
  input : δ → Chart
  output : δ → Chart
  ins : Separated input
  outs : Separated output
  value : U.T → Line
  regular : Regular (C := U) value
  acts : ∀ i j x, restrict s z.value i (input j x) = output j (value i x)

variable {z z' : State A C α} {s : U.T ⊆ C.T}

namespace Binding
variable (B : Binding z s δ)

def child : State A U (α × δ) where
  m := z.m
  a := nested z.a B.ins
  b := nested z.b B.outs
  port := z.port
  macro_range := z.macro_range
  value := B.value
  regular := B.regular
  carries := by
    rintro ⟨p,i,j⟩ x
    have e := selected z s (p,i) (B.input j x)
    refine e.trans ?_
    change (Pattern.boxes U z.b (p,i)) (restrict s z.value p (B.input j x)) =
      (Pattern.boxes U z.b (p,i)) (B.output j (B.value p x))
    rw [B.acts]

def program (v : U.T → Line) (p : U.T) : Line :=
  paste B.outs (fun _ => v p * (B.value p)⁻¹) * restrict s z.value p

theorem program_regular {v : U.T → Line} (hv : Regular (C := U) v) :
    Regular (C := U) (B.program v) := by
  have hr : Regular (C := U) (restrict s z.value) := by
    obtain ⟨r,h⟩ := z.regular
    exact ⟨r,fun p q e => h ⟨p,s p.property⟩ ⟨q,s q.property⟩ e⟩
  exact (hv.zip B.regular (fun a b => paste B.outs (fun _ => a * b⁻¹))).zip hr (· * ·)

theorem program_on (v : U.T → Line) (i : U.T) (j : δ) (x : ℝ) :
    B.program v i (B.input j x) = B.output j (v i x) := by
  change paste B.outs (fun _ => v i * (B.value i)⁻¹) (restrict s z.value i (B.input j x)) = _
  rw [B.acts,paste_on]
  change B.output j (v i ((B.value i).symm (B.value i x))) = _
  rw [OrderIso.symm_apply_apply]

theorem program_off (v : U.T → Line) (i : U.T) {x : ℝ} (hx : ¬ Hit B.input x) :
    B.program v i x = restrict s z.value i x := by
  change paste B.outs (fun _ => v i * (B.value i)⁻¹) (restrict s z.value i x) = _
  apply paste_off B.outs
  rintro ⟨j,y,hy⟩
  exact hx ⟨j,(B.value i).symm y,(restrict s z.value i).injective
    (by rw [B.acts,OrderIso.apply_symm_apply,hy])⟩

def next (v : U.T → Line) (hv : Regular (C := U) v) :=
  alter z s (B.program v) (B.program_regular hv)

def assign (v : U.T → Line) (hv : Regular (C := U) v) : Binding (B.next v hv) s δ where
  input := B.input
  output := B.output
  ins := B.ins
  outs := B.outs
  value := v
  regular := hv
  acts i j x := by
    change restrict s (put s z.value (B.program v)) i (B.input j x) = _
    rw [put_selected,B.program_on]

theorem modify_eq (v : U.T → Line) :
    modify (Pattern.ports U B.child.a B.child.b) (z.m.s (Base.extra A)) B.value v =
      modify (Pattern.ports U z.a z.b) (z.m.s (Base.extra A))
        (restrict s z.value) (B.program v) := by
  ext x
  by_cases hx : Hit (Pattern.boxes U z.a) x
  · obtain ⟨⟨p,i⟩,y,rfl⟩ := hx
    have e := (selected z s).changed (B.program v) (p,i) y
    refine Eq.trans ?_ e.symm
    by_cases hy : Hit B.input y
    · obtain ⟨j,t,rfl⟩ := hy
      have g := B.child.carries.changed v (p,i,j) t
      refine g.trans ?_
      change Pattern.boxes U z.b (p,i) (B.output j (v p t)) =
        Pattern.boxes U z.b (p,i) (B.program v p (B.input j t))
      rw [B.program_on]
    have h : ¬ Hit (Pattern.boxes U B.child.a) (Pattern.boxes U z.a (p,i) y) := by
      rintro ⟨⟨q,k,j⟩,t,he⟩
      change Pattern.boxes U z.a (q,k) (B.input j t) = _ at he
      have eq := z.a.apart U he
      obtain rfl := congrArg Prod.fst eq
      obtain rfl := congrArg Prod.snd eq
      exact hy ⟨j,t,(Pattern.boxes U z.a _).inj he⟩
    refine (B.child.carries.off v h).trans ((selected z s (p,i) y).trans ?_)
    exact congrArg (Pattern.boxes U z.b (p,i)) (B.program_off v p hy).symm
  have h : ¬ Hit (Pattern.boxes U B.child.a) x := by
    rintro ⟨⟨p,i,j⟩,t,he⟩
    exact hx ⟨(p,i),B.input j t,he⟩
  exact (B.child.carries.off v h).trans ((selected z s).off (B.program v) hx).symm

theorem change_tuple (v : U.T → Line) (hv : Regular (C := U) v) :
    (B.child.change v hv).m.s = (B.next v hv).m.s := by
  unfold next
  rw [alter_tuple,← B.modify_eq]
  rfl

theorem state_ext {y y' : State A U δ} (hs : y.m.s = y'.m.s) (hd : y.m.π = y'.m.π)
    (ha : y.a = y'.a) (hb : y.b = y'.b) (hp : y.port = y'.port) (hv : y.value = y'.value) :
    y = y' := by
  rcases y with ⟨⟨s,π,_,_⟩,a,b,p,_,v,_,_⟩
  rcases y' with ⟨⟨t,π',_,_⟩,a',b',p',_,v',_,_⟩
  dsimp only at hs hd ha hb hp hv
  subst t π' a' b' p' v'
  rfl

theorem change_child (v : U.T → Line) (hv : Regular (C := U) v) :
    B.child.change v hv = (B.assign v hv).child :=
  state_ext (B.change_tuple v hv) rfl rfl rfl rfl rfl

theorem stage {G : Stage A} {s : U.T ⊆ G.C.T} {z : State A G.C G.α}
    (B : Binding z s δ) (hz : z ∈ G.states) (v : U.T → Line) (hv : Regular (C := U) v) :
    B.next v hv ∈ G.states :=
  Arena.inside G hz _ _ _

end Binding
end
end K2180.Recursion.Child

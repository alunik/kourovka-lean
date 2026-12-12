import K2180.GenericHistory
import K2180.RecursionControlAssign

/-! All-terminal and free-terminal changes to a controller preserve the
recorded trace. The background conjugator is only needed for the historical
update, so both operations are also allowed before it is installed. -/

noncomputable section
namespace K2180.Recursion.Child.Control.Trace

open Arena Local History Set Generic.Fibers

variable {A : Base.Alphabet} {C U : Sites} {α κ : Type} {z y : State A C α}
  {sub : U.T ⊆ C.T} {access u v k w : Word A.d}
  {D : Control z sub κ access u v k} (T : D.Trace w)
  (D' : Control y sub κ access u v k)

theorem ratio_eval
    (e : eval y.m.s (Access.repair access u v k) =
      paste D.ctrl.targets (fun i => paste D.f.sep (fun _ => (D'.a i).q * (D.a i).q⁻¹)) *
        eval z.m.s (Access.repair access u v k)) :
    eval y.m.s (Access.repair access u v k) =
      T.F.write T.W (Generic.Fibers.ratio T.H (T.Q D.B.q) (T.Q D'.B.q)) *
        eval z.m.s (Access.repair access u v k) := by
  rw [e]
  refine congrArg (· * eval z.m.s (Access.repair access u v k)) ?_
  apply T.target.revise D.ctrl.targets T.distinct T.binary D.B.q D'.B.q
  · intro t j x
    rw [paste_on,D.track.param,D'.track.param]
  · intro t x hx
    exact paste_off _ _ hx

def revise (he : D'.B.occurrences = D.B.occurrences)
    (hy : D'.Y = D.Y) (hc : D'.f.c = D.f.c)
    (ht : y.m.s = replace z.m.s (Base.extra A) D.B.occurrences D.B.q D'.B.q)
    (hr : eval y.m.s (Access.repair access u v k) =
      T.F.write T.W (Generic.Fibers.ratio T.H (T.Q D.B.q) (T.Q D'.B.q)) *
        eval z.m.s (Access.repair access u v k)) : D'.Trace w := by
  have new : T.F.Along y.m.s w T.W T.H (T.Q D'.B.q) := by
    rw [ht]
    exact T.correspondence.along D.B.occurrence_carries T.distinct T.cost T.current _
  have read := rewritten T.readout hr
  refine ⟨T.I,T.small,T.F,T.S,T.site,T.H,T.initial,?_,?_,?_,?_,T.distinct,
    T.binary,T.cost,T.original,new,read.1⟩
  · rw [T.reference,ht,replace,Function.update_of_ne (Base.different A).symm]
  · have inv : ∀ i, T.F.walk w i ∈ T.W ↔ i ∈ T.W := T.F.protected_iff _ _
    have base := T.original.word inv
    simp only [one_zpow] at base
    have ht' := ht.trans (T.correspondence.replacement D.B.occurrence_carries D'.B.q)
    have guard := T.current.confined (T.F.protected_shields w (T.F.calls (Base.extra A) T.S))
    apply (T.F.restricted T.W).update (T.F.protectedPerm w T.W inv)
      (pow T.H (T.Q D.B.q)) (pow T.H (T.Q D'.B.q))
      (fun i => T.Q D'.B.q i.val ^ (T.H (T.F.walk w i.val) - T.H i.val))
      base T.acted T.readout (new.word inv) read.1 _ _ read.2
    · intro i
      change T.Q D'.B.q i.val ^ (T.H (T.F.walk w i.val) - T.H i.val) *
        T.Q D'.B.q i.val ^ T.H i.val = T.Q D'.B.q (T.F.walk w i.val) ^ T.H (T.F.walk w i.val)
      rw [show T.Q D'.B.q (T.F.walk w i.val) = T.Q D'.B.q i.val from
        T.distinct.same D'.B.q i.val i.property,← zpow_add,sub_add_cancel]
    · intro x hx
      rw [ht',apply_eval,apply_eval]
      refine Correction.first_visit _ _ (T.F.D (T.F.calls (Base.extra A) T.S)) ?_ _ _
        (mt (@guard x) hx)
      intro b y hy
      exact replace_fixed (T.correspondence.carries D.B.occurrence_carries) _ b y
        (mt (fun hh => T.F.port_mask (Base.extra A) T.S b hh) hy)
  · rw [he]
    exact T.correspondence
  · rw [hy,hc]
    exact T.target

section Assign

variable (p : U.T → Term → Line) (hp : Regular (C := U) p)
    (hw : (D.next p hp).read access)
    (hu : eval (D.next p hp).m.s u = eval z.m.s u)
    (hv : eval (D.next p hp).m.s v = eval z.m.s v)
    (hk : eval (D.next p hp).m.s k = eval z.m.s k)

def assign : (D.assign p hp hw hu hk).Trace w :=
  T.revise (D.assign p hp hw hu hk) rfl rfl rfl (D.terminal_tuple p hp)
    (T.ratio_eval _ (D.assign_eval p hp hw hu hv hk))

end Assign

section Free

variable (r : U.T → Line) (hr : Regular (C := U) r)
    (hw : (D.B.binding.next r hr).read access)
    (hu : eval (D.B.binding.next r hr).m.s u = eval z.m.s u)
    (hv : eval (D.B.binding.next r hr).m.s v = eval z.m.s v)
    (hk : eval (D.B.binding.next r hr).m.s k = eval z.m.s k)

def freeAssign : (D.freeAssign r hr hw hu hk).Trace w :=
  T.revise (D.freeAssign r hr hw hu hk) rfl rfl rfl (D.B.free_tuple r hr)
    (T.ratio_eval _ (D.free_eval r hr hw hu hv hk))

def free_update (c : Word A.d) (hc : eval (D.B.binding.next r hr).m.s c = eval z.m.s c)
    (anchor : eval T.initial w = eval z.m.s c * z.m.s (Base.ref A) * (eval z.m.s c)⁻¹) :
    History.Update z.m.s (D.B.binding.next r hr).m.s (Base.ref A) w (Access.repair access u v k) c :=
  T.correspondence.update D.B.occurrence_carries (D.B.free_tuple r hr)
    (Base.different A).symm T.distinct T.cost T.original T.current anchor hc T.readout
    (T.ratio_eval (D.freeAssign r hr hw hu hk) (D.free_eval r hr hw hu hv hk))

end Free

#print axioms enlarged
#print axioms assign
#print axioms freeAssign
#print axioms free_update
end K2180.Recursion.Child.Control.Trace

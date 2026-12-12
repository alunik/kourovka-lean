import K2085.VoltageSlots

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace K2085.Voltage.Slots
variable {α V I : Type} [Fintype I] [Fintype V] {w : Word α}
variable {R : Rich w V I} {x : α} {P B : ℕ} {z : α × V → ZMod P}
variable {l : List (Switch R x)} (A : Slots z B l) (i : AtGen w x)

def changePort : V × ZMod P → V × ZMod P :=
  Function.extend A.port (fun q => A.port (q.1,!q.2)) id

include i in
theorem change_at (r : Fin l.length) (b : Bool) :
    A.changePort (A.port (r,b)) = A.port (r,!b) :=
  (A.port_inj i).extend_apply _ _ _

theorem change_out {u : V × ZMod P} (h : ¬∃ q, A.port q = u) :
    A.changePort u = u := by
  exact Function.extend_apply' _ _ _ h

include i in
theorem change_twice (u : V × ZMod P) :
    A.changePort (A.changePort u) = u := by
  by_cases h : ∃ q, A.port q = u
  · obtain ⟨⟨r,b⟩,rfl⟩ := h
    rw [A.change_at i,A.change_at i,Bool.not_not]
  · rw [A.change_out h, A.change_out h]

def exchange (i : AtGen w x) : Equiv.Perm (V × ZMod P) :=
  ⟨A.changePort,A.changePort,A.change_twice i,A.change_twice i⟩

def route (i : AtGen w x) (y : α) : Equiv.Perm (V × ZMod P) :=
  if y = x then (A.exchange i).trans (raw R z y) else raw R z y

theorem route_at (u : V × ZMod P) (j : Phase w) :
    adv w (A.route i) (StateAt w (raw R z) u j) =
      adv w (raw R z) (StateAt w (raw R z)
        (if (rhs w j).1 = x then A.changePort u else u) j) := by
  cases hx : (rhs w j).2 <;> by_cases hy : (rhs w j).1 = x <;>
    simp [adv,StateAt,step,route,exchange,hx,hy]

theorem event_step (r : Fin l.length) (t : Tag w x) :
    adv w (A.route i) (A.event r t) = adv w (raw R z) (A.event r (other t)) := by
  rw [event,event,A.at_pos,A.at_pos,A.route_at i, ite_eq_left t.2.property]
  exact congrArg (fun u => adv w (raw R z) (StateAt w (raw R z) u t.2.val))
    (A.change_at i r t.1)

omit [Fintype V] in
theorem state_rep (s : Lift w V P) :
    ∃ u j, s = StateAt w (raw R z) u j := by
  refine ⟨(EdgeAt w (raw R z) s).2,s.2,?_⟩
  rcases s with ⟨u,j⟩
  cases hx : (rhs w j).2 <;> simp [StateAt,EdgeAt,adv,step,hx]

theorem route_cases (s : Lift w V P) :
    adv w (A.route i) s = adv w (raw R z) s ∨
      ∃ r t, s = A.event r t := by
  obtain ⟨u,j,rfl⟩ := state_rep (R := R) (z := z) s
  by_cases hx : (rhs w j).1 = x
  · by_cases h : ∃ q, A.port q = u
    · obtain ⟨⟨r,b⟩,rfl⟩ := h
      refine Or.inr ⟨r,(b,⟨j,hx⟩),?_⟩
      rw [event,A.at_pos]
      rfl
    · left
      rw [A.route_at i,ite_eq_left hx,A.change_out h]
  · left
    rw [A.route_at i,ite_eq_right hx]

theorem event_live (r : Fin l.length) (t : Tag w x) :
    R.live (down (A.event r t)) := by
  rw [event,down_walk]
  exact tr_live R (tr_base R _ _)

omit [Fintype V] in
theorem raw_down (s : Lift w V P) :
    down (adv w (raw R z) s) = adv w R.p (down s) := by
  obtain ⟨⟨v,h⟩,j⟩ := s
  exact congrArg down (raw_step R z (v,j) h)

def window (i : AtGen w x) : Window w (V × ZMod P) where
  p := A.route i
  live s := R.live (down s)
  stable s := by
    rcases A.route_cases i s with h|⟨r,t,rfl⟩
    · rw [h,raw_down,R.stable]
    · rw [A.event_step i,raw_down,R.stable]
      exact iff_of_true (A.event_live _ _) (A.event_live _ _)
  good v := R.good v.1
  outside v := R.outside v.1
  missed := by
    obtain ⟨v,j,h⟩ := R.missed
    exact ⟨(v,0),j,h⟩

end K2085.Voltage.Slots

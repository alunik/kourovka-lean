import Cartesian.Split
import Cartesian.Initial
import Cartesian.Layer
import Cartesian.Lift
import Cartesian.Tail

set_option autoImplicit false
universe u
namespace Cartesian
open Subgroup

variable {S : Type u} [Group S] [IsSimpleGroup S]

theorem go_down (s : Seed S) (X : State S) (L : Layer X.A)
    (ne : ¬ L.q.range.subgroupOf X.H ≤ X.p.ker) :
    ∃ Y : State S, Nonempty (Link X Y) := by
  let K := L.q.range.subgroupOf X.H
  have hn : K.Normal := L.image.comap _
  obtain ⟨m,lt,full⟩ := tail s X.f X.p X.ev X.m X.full K hn ne
  let g := Lift.φ X.H L.root L.q
  have enough : Full (X.f.comp g) m := by
    intro y hy zero
    obtain ⟨k,hk⟩ := full y hy zero
    obtain ⟨u,hu⟩ := Lift.onto X.H L.root L.q k.val k.property
    refine ⟨u,?_⟩
    change X.f (Lift.φ X.H L.root L.q u) = y
    rw [hu]
    exact hk
  let Y : State S :=
    ⟨L.child,L.ready,Lift.pull X.H L.root L.q, X.d+1,
      Lift.depth X.H L.root L.q L.normal X.depth,
      X.f.comp g,X.p.comp g,fun u => X.ev (g u),m,enough⟩
  have hQ (u : Y.H) : L.Q u.val = (g u : X.A.total) :=
    L.Q_eq (Lift.castIn X.H L.root L.q u)
  have mem (u : Y.H) : L.Q u.val ∈ X.H := by
    rw [hQ]
    exact (g u).property
  refine ⟨Y, ⟨⟨L.Q,L.lower,mem,?_,lt⟩⟩⟩
  intro u
  exact congrArg X.f (show (⟨L.Q u.val,mem u⟩ : X.H) = g u from Subtype.ext (hQ u))

theorem descend (s : Seed S) (X : State S) : ∃ Y : State S, Nonempty (Link X Y) := by
  obtain ⟨x,hx⟩ := X.surj s.b
  obtain ⟨L,R,h⟩ := layers X.ready x.val
  rcases split_piece s X.H X.d X.depth X.p X.surj x hx L.q.range R.q.range
    L.image R.image h with a|a
  · exact go_down s X L a
  · exact go_down s X R a

theorem chain (s : Seed S) (X : State S) :
    ∃ Z : ℕ → State S, Nonempty (∀ n, Link (Z n) (Z (n+1))) := by
  classical
  let next := fun Y : State S => (descend s Y).choose
  let Z := fun n : ℕ => next^[n] X
  refine ⟨Z, ⟨fun n => ?_⟩⟩
  change Link (Z n) (next^[n+1] X)
  rw [Function.iterate_succ_apply']
  exact (descend s (Z n)).choose_spec.some

end Cartesian

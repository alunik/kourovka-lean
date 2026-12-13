import K228.LampAut
import K228.Basic
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

noncomputable section
namespace K228
universe u
variable {G : Type u} [Group G] [LinearOrder G]
abbrev Cut (G : Type u) [Group G] [LinearOrder G] := {D : Subgroup G // Conv D}
abbrev St (d : Cut G) := Subgroup.normalizer (d.val : Set G)

structure Coords (d : Cut G) where
  X : Type u
  [add : AddCommGroup X]
  [ord : LinearOrder X]
  [compat : IsOrderedAddMonoid X]
  lin : St d →* (X ≃+o X)
  trivial : ∀ r : St d, (r : G) ∈ d.val → lin r = 1
  v : X
  vpos : 0 < v
  expand : ∀ r : St d, 1 < (r : G) → (r : G) ∉ d.val → v < lin r v

attribute [instance] Coords.add Coords.ord Coords.compat
abbrev Sys (G : Type u) [Group G] [LinearOrder G] := ∀ d : Cut G, Coords d

structure Atom (C : Sys G) where
  d : Cut G
  r : G
  b : (C d).X
  f : (C d).X → G
  wf : Set.IsWF {z | f z ≠ 1}

structure Word (C : Sys G) where
  l : List (Atom C)
  g : G

variable {C : Sys G}
def At (d : Cut G) (a : Atom C) : Prop := a.d = d ∧ a.r ∈ St d

theorem wf_pre {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Set β} {f : α → β}
    (hs : s.IsWF) (hf : StrictMono f) : (f ⁻¹' s).IsWF := by
  let F : (f ⁻¹' s) → s := fun x => ⟨f x.val, x.property⟩
  exact Subrelation.wf (fun {a b} (h : a.val < b.val) => show (F a).val < (F b).val from hf h)
    (InvImage.wf F hs)

def move (h : G) (a : Atom C) : Atom C := { a with r := h * a.r }
def revA (a : Atom C) : Atom C where
  d := a.d
  r := a.r
  b := -a.b
  f z := (a.f (z + a.b))⁻¹
  wf := by
    have hh : StrictMono (fun z : (C a.d).X => z + a.b) := fun _ _ h => add_lt_add_left h _
    exact (wf_pre a.wf hh).mono (by intro x hx; simpa [Set.mem_preimage] using hx)

namespace Word
def tail (g : G) : Word C := ⟨[], g⟩
def single (a : Atom C) : Word C := ⟨[a], 1⟩
def norm (h : G) (w : Word C) : Word C := ⟨w.l.map (move h), h * w.g * h⁻¹⟩
def len (w : Word C) : ℕ := w.l.length

instance : One (Word C) := ⟨⟨[],1⟩⟩
instance : Mul (Word C) := ⟨fun w v => ⟨w.l ++ v.l.map (move w.g), w.g * v.g⟩⟩
instance : Star (Word C) := ⟨fun w => ⟨w.l.reverse.map (fun a => move w.g⁻¹ (revA a)), w.g⁻¹⟩⟩
end Word
end K228

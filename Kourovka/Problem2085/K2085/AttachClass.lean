import K2085.AttachBase
import Mathlib.GroupTheory.Perm.Cycle.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Attach
open Equiv.Perm
variable {α U : Type} {w : Word α}

theorem cycle_next {p : Equiv.Perm U} {u v : U} (h : p u = v) :
    p.SameCycle u v := ⟨1, by rw [zpow_one,h]⟩

theorem cycle_pow {p : Equiv.Perm U} {u v : U} {n : ℕ} (h : (p ^ n) u = v) :
    p.SameCycle u v := ⟨n, by rw [zpow_natCast,h]⟩

variable (W : Window w U)

def cls (s : U × Phase w) : Quotient (SameCycle.setoid (adv w W.p)) :=
  Quotient.mk _ s

/-- Only classes containing live states receive an ordinary label. -/
abbrev Labels := {b : Quotient (SameCycle.setoid (adv w W.p)) //
  ∃ s, W.live s ∧ cls W s = b}

def code (s : U × Phase w) (hs : W.live s) : Labels W :=
  ⟨cls W s, s, hs, rfl⟩

theorem code_eq (s t : U × Phase w) (hs : W.live s) (ht : W.live t) :
    code W s hs = code W t ht ↔ (adv w W.p).SameCycle s t := by
  rw [Subtype.ext_iff]
  change cls W s = cls W t ↔ _
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def label (s : U × Phase w) : Option (Labels W) :=
  if hs : W.live s then some (code W s hs) else none

theorem label_live (s : U × Phase w) (hs : W.live s) :
    label W s = some (code W s hs) := dite_eq_left hs

theorem label_ordinary (s : U × Phase w) :
    W.live s ↔ label W s ≠ none := by
  by_cases h : W.live s <;> simp [label,h]

theorem label_onto (a : Labels W) : ∃ s, label W s = some a := by
  obtain ⟨s,hs,he⟩ := a.property
  exact ⟨s,(label_live W s hs).trans (congrArg some (Subtype.ext he))⟩

theorem live_pow (s : U × Phase w) (hs : W.live s) (n : ℕ) :
    W.live ((adv w W.p ^ n) s) := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact (W.stable _).mpr ih

theorem label_orbit [Finite U] (s t : U × Phase w) (hs : W.live s) :
    label W s = label W t ↔ ∃ n : ℕ, (adv w W.p ^ n) s = t := by
  constructor
  · intro he
    have ht : W.live t := (label_ordinary W t).mpr (he ▸ (label_ordinary W s).mp hs)
    rw [label_live W s hs, label_live W t ht, Option.some.injEq,code_eq] at he
    exact he.exists_nat_pow_eq
  · rintro ⟨n,rfl⟩
    rw [label_live W s hs, label_live W _ (live_pow W s hs n), Option.some.injEq,code_eq]
    exact cycle_pow (n := n) rfl

end K2085.Attach

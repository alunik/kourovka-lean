import K2180.GenericSystem
import K2180.GenericUpdate

/-! At all occurrences belonging to a protected trace, only nonzero
forward traversals constrain the local choice of the new parameter. -/

noncomputable section
namespace K2180.Generic.Fibers
open Set History Ports

variable {I T β : Type} {d : ℕ} (L : Fibers I d)

def entry (a : Letter d) (j : I) : I := if a.2 then j else L.turn a j

/-- Different neighborhoods can carry independent parameters, even within
one repeated coarse type. A zero exponent imposes no constraint. -/
def Aligned (w : Word d) (W : Set I) (m : Fin d → I → ℤ)
    (actual expected : I → Line) : Prop :=
  ∀ i ∈ W, ∀ a u v, w = u ++ a :: v →
    m a.1 (L.entry a (L.walk v i)) ≠ 0 →
      actual (L.entry a (L.walk v i)) = expected i

def Powers (m : Fin d → I → ℤ) (actual : I → Line) (a : Fin d) (i : I) : Line :=
  actual i ^ m a i

/-- A controller family is admitted wherever it does not hit any letter
position of any protected trace. This includes inverse uses. -/
def Away (w : Word d) (W : Set I) (B : Copies β T) (site : Fin d) : Prop :=
  ∀ i ∈ W, ∀ a u v, w = u ++ a :: v → ∀ y,
    L.box (L.walk v i) y ∉ portSet B site a

variable {L} {s : Tuple d} {W : Set I} {H : I → ℤ} {w : Word d}
  {actual expected : I → Line} {m : Fin d → I → ℤ}

lemma entry_step (a : Letter d) (j : I)
    (hd : ∀ b i, m b i = H (L.act b i) - H i)
    (ha : m a.1 (L.entry a j) ≠ 0 → actual (L.entry a j) = expected j) :
    L.step (Powers m actual) a j = expected j ^ (H (L.turn a j) - H j) := by
  have he : Powers m actual a.1 (L.entry a j) =
      expected j ^ (H (L.act a.1 (L.entry a j)) - H (L.entry a j)) := by
    rw [Powers, ← hd]
    by_cases hz : m a.1 (L.entry a j) = 0
    · rw [hz, zpow_zero,zpow_zero]
    · rw [ha hz]
  rcases a with ⟨a,_|_⟩
  · change (Powers m actual a ((L.act a).symm j))⁻¹ =
      expected j ^ (H ((L.act a).symm j) - H j)
    change Powers m actual a ((L.act a).symm j) =
      expected j ^ (H (L.act a ((L.act a).symm j)) - H ((L.act a).symm j)) at he
    rw [he, Equiv.apply_symm_apply, ← zpow_neg, neg_sub]
  · exact he

theorem Aligned.along (ha : L.Aligned w W m actual expected) (hs : L.Coherent s)
    (hd : ∀ b i, m b i = H (L.act b i) - H i) :
    L.Along (L.twist s (Powers m actual)) w W H expected := by
  intro i hi a u v he y
  rw [twist_signed hs, entry_step (expected := fun _ => expected i) a (L.walk v i)
    hd (ha i hi a u v he)]

theorem Along.away {B : Copies β T} {site : Fin d} {p : T → Line}
    (ha : L.Along s w W H expected) (hh : L.Away w W B site)
    (hc : Carries B (s site) p) (p' : T → Line) :
    L.Along (replace s site B p p') w W H expected := by
  intro i hi a u v he y
  rw [replace_fixed hc p' a _ (hh i hi a u v he y), ha i hi a u v he y]

end K2180.Generic.Fibers

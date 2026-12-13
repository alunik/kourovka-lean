import K228.FinalCone
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Nat.Basic

namespace K228.Final
universe u

/-- Bundling each stage keeps its original order attached under iteration. -/
structure Stage where
  T : Type u
  [grp : Group T]
  [ord : LinearOrder T]
  [left : MulLeftMono T]
  [right : MulRightMono T]

attribute [instance] Stage.grp Stage.ord Stage.left Stage.right

structure Chain where
  A : ℕ → Stage.{u}
  step : ∀ n, (A n).T →* (A (n + 1)).T
  mono : ∀ n, StrictMono (step n)
  solve : ∀ n (a x y : (A n).T), 1 < a → N a x → N a y → Meets (step n x) (step n y)

namespace Chain
variable (S : Chain.{u})

abbrev T (i : ℕ) := (S.A i).T

def push {i j : ℕ} (h : i ≤ j) (x : S.T i) : S.T j :=
  Nat.leRecOn (C := S.T) h (fun {k} => S.step k) x

theorem push_self {i : ℕ} (x : S.T i) : S.push le_rfl x = x :=
  Nat.leRecOn_self (C := S.T) (next := fun {k} => S.step k) x

theorem push_succ {i j : ℕ} (h : i ≤ j) (x : S.T i) :
    S.push (Nat.le.step h) x = S.step j (S.push h x) :=
  Nat.leRecOn_succ (C := S.T) (next := fun {k} => S.step k) h x

theorem push_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : S.T i) :
    S.push (h.trans h') x = S.push h' (S.push h x) :=
  Nat.leRecOn_trans (C := S.T) (next := fun {k} => S.step k) h h' x

theorem push_mono {i j : ℕ} (h : i ≤ j) : StrictMono (S.push h) := by
  intro x y hxy
  induction h with
  | refl => simpa only [push_self]
  | step h ih => rw [S.push_succ h, S.push_succ h]; exact S.mono _ ih

def link (i j : ℕ) (h : i ≤ j) : S.T i →* S.T j where
  toFun := S.push h
  map_one' := by
    induction h with
    | refl => exact S.push_self _
    | step h ih => rw [S.push_succ h, ih, map_one]
  map_mul' x y := by
    induction h with
    | refl => simp only [push_self]
    | step h ih => rw [S.push_succ h, S.push_succ h, S.push_succ h, ih, map_mul]

instance directed : DirectedSystem S.T (S.link · · ·) where
  map_self _ x := S.push_self x
  map_map _ _ _ h k x := (S.push_comp h k x).symm

theorem link_mono (i j : ℕ) (h : i ≤ j) : StrictMono (S.link i j h) := S.push_mono h

abbrev Out := DirectLimit S.T S.link

noncomputable def incl (i : ℕ) : S.T i →* S.Out where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' _ _ := (DirectLimit.mul_def ..).symm

theorem inj (i : ℕ) : Function.Injective (S.incl i) :=
  DirectLimit.mk_injective S.link (fun j k h => (S.link_mono j k h).injective) i

theorem incl_link {i j : ℕ} (h : i ≤ j) (x : S.T i) :
    S.incl j (S.link i j h x) = S.incl i x :=
  DirectLimit.mk_apply i j x h

theorem incl_step (i : ℕ) (x : S.T i) :
    S.incl (i + 1) (S.step i x) = S.incl i x := by
  have he := S.incl_link (Nat.le.step (le_refl i)) x
  change S.incl (i+1) (S.push _ x) = _ at he
  rwa [S.push_succ (le_refl i), S.push_self] at he

theorem joint (x y : S.Out) :
    ∃ (i : ℕ) (a b : S.T i), S.incl i a = x ∧ S.incl i b = y := by
  obtain ⟨i, a, b, ha, hb⟩ := DirectLimit.exists_eq_mk₂ S.link x y
  exact ⟨i, a, b, ha.symm, hb.symm⟩

/-- Strict positivity can be checked in any representing stage. -/
def pos : Set S.Out :=
  {x | DirectLimit.lift S.link (fun i a => (1 : S.T i) < a)
    (fun i j h a => propext (by
      simpa only [map_one] using ((S.link_mono i j h).lt_iff_lt (a := 1) (b := a)).symm)) x}

theorem pos_incl (i : ℕ) (x : S.T i) : S.incl i x ∈ S.pos ↔ 1 < x := Iff.rfl

theorem good : Cone S.pos := by
  constructor
  · rw [← map_one (S.incl 0), S.pos_incl]
    exact lt_irrefl _
  · intro x y
    obtain ⟨i, a, b, rfl, rfl⟩ := S.joint x y
    rw [← map_mul, S.pos_incl, S.pos_incl, S.pos_incl]
    exact fun ha hb => one_lt_mul_of_lt_of_le' ha hb.le
  · intro g x
    obtain ⟨i, b, a, rfl, rfl⟩ := S.joint g x
    rw [← map_inv, ← map_mul, ← map_mul, S.pos_incl, S.pos_incl]
    exact fun ha => posN ha (.conj _)

theorem full : Spans S.pos := by
  intro x
  obtain ⟨i, a, _, rfl, _⟩ := S.joint x x
  rcases lt_trichotomy 1 a with h | h | h
  · exact .inr (.inl ((S.pos_incl i a).mpr h))
  · exact .inl (h ▸ map_one (S.incl i))
  · right; right
    rw [← map_inv, pos_incl]
    simpa using mul_lt_mul_right h a⁻¹

@[instance_reducible] noncomputable def order : LinearOrder S.Out :=
  coneOrder S.pos S.good S.full

theorem incl_mono (i : ℕ) : letI := S.order; StrictMono (S.incl i) := by
  let _ := S.order
  intro x y h
  apply lt_of_le_of_ne
  · change Rel S.pos _ _
    right
    rw [← map_inv, ← map_mul, S.pos_incl]
    simpa using mul_lt_mul_right h x⁻¹
  · exact fun he => h.ne (S.inj i he)

end Chain
end K228.Final

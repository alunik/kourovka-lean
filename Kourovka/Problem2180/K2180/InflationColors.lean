import K2180.InflationHalves

/-! Global density of colors between distinct signed or fixed blocks. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace K2180.Inflation
open Sheets Set

structure Pattern {X : Type} [LinearOrder X] (f : X ≃o X) : Prop where
  mixed : ∀ (x y : X), (∀ n : ℤ, (f ^ n) x < y) →
    (∃ w ∈ Icc x y, f w ≠ w) → ∀ c : Ordering,
      ∃ z : X, x < z ∧ z < y ∧ cmp (f z) z = c
  solid : ∀ x : X, f x = x →
    ∃ a b : X, a < x ∧ x < b ∧ ∀ z ∈ Ioo a b, f z = z

namespace Cloud
variable {G : Subgroup Perm} (A : Cloud G) (C : Cocycle G) (s : SignedGroup G)
variable {g : G} (hg : pos g)

theorem inc_power (p : A.Spot) (n : ℤ) :
    (A.inc C s hg ^ n) p = A.send C (g ^ n) p := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero,A.send_one]; rfl
  | succ k ih =>
    rw [add_comm,advance,zpow_add,zpow_one,zpow_one,A.send_mul C s,ih]
    rfl
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm,advance,zpow_add,zpow_neg_one,zpow_neg_one,
      A.send_mul C s,ih]
    rfl

theorem inc_down (p : A.Spot) : A.down (A.inc C s hg p) = g.val (A.down p) := rfl

theorem separated {p q : A.Spot} (l : ∀ n : ℤ, (A.inc C s hg ^ n) p < q) (n : ℤ) :
    (g ^ n).val (A.down p) ≤ A.down q := by
  have e := A.down_mono (l n).le
  rw [A.inc_power C s hg,A.send_down] at e
  exact e

theorem boundary_sample {p q : A.Spot}
    (l : ∀ n : ℤ, (A.inc C s hg ^ n) p < q)
    (m : ∃ w ∈ Icc p q, A.inc C s hg w ≠ w) :
    ∃ z : A.E, z.val ∈ Icc (A.down p) (A.down q) ∧ Boundary g z.val := by
  obtain ⟨w,⟨a,b⟩,hw⟩ := m
  have h : A.down w ∈ Icc (A.down p) (A.down q) := ⟨A.down_mono a,A.down_mono b⟩
  by_cases he : g.val (A.down w) = A.down w
  · exact ⟨A.base w,h,he,fun k => hw (A.send_local C s k)⟩
  obtain ⟨z,hz,kz,bz⟩ := A.gap s hg (A.base p).property (A.base q).property
    (A.separated C s hg l) ⟨_,h,he⟩
  exact ⟨⟨z,hz⟩,kz,bz⟩

theorem across (hC : C.Full) {x y z : A.E} (hxy : x.val < y.val)
    (hz : z.val ∈ Icc x.val y.val) (bz : Boundary g z.val)
    (a b : Bool) (t u : ℚ) (c : Ordering) :
    ∃ w, A.pt x a t < w ∧ w < A.pt y b u ∧ cmp (A.inc C s hg w) w = c := by
  rcases hz.1.eq_or_lt with ex|lx
  · have e : x = z := Subtype.ext ex
    subst z
    obtain ⟨r,l,k⟩ := (A.half_sides C s hg hC bz a t c).2
    exact ⟨_,A.strict _ _ l,A.under hxy,k⟩
  rcases hz.2.eq_or_lt with ey|ly
  · have e : z = y := Subtype.ext ey
    subst z
    obtain ⟨r,l,k⟩ := (A.half_sides C s hg hC bz b u c).1
    exact ⟨_,A.under hxy,A.strict _ _ l,k⟩
  obtain ⟨r,_,k⟩ := (A.half_sides C s hg hC bz false 0 c).1
  exact ⟨_,A.under lx,A.under ly,k⟩

theorem pattern (hC : C.Full) : Pattern (A.inc C s hg) := by
  constructor
  · intro p q l m c
    obtain ⟨x,a,t,rfl⟩ := A.decom p
    obtain ⟨y,b,u,rfl⟩ := A.decom q
    obtain ⟨z,kz,bz⟩ := A.boundary_sample C s hg l m
    change z.val ∈ Icc x.val y.val at kz
    have h := l 0
    rw [zpow_zero] at h
    rcases A.lt_iff.mp h with hxy|⟨rfl,ab⟩
    · exact A.across C s hg hC hxy kz bz a b t u c
    have ex : z = x := Subtype.ext (le_antisymm kz.2 kz.1)
    subst z
    rcases ab with ab|⟨rfl,_⟩
    · obtain ⟨r,d,k⟩ := (A.half_sides C s hg hC bz a t c).2
      exact ⟨_,A.strict _ _ d,A.lt_iff.mpr (.inr ⟨rfl,.inl ab⟩),k⟩
    exact A.half_mixed C s hg hC bz.1 a l m c
  · intro p hp
    obtain ⟨x,a,t,rfl⟩ := A.decom p
    have hx : g.val x.val = x.val := congrArg A.down hp
    exact A.half_solid C s hg hC hx a hp

end Cloud
#print axioms Cloud.pattern
end K2180.Inflation

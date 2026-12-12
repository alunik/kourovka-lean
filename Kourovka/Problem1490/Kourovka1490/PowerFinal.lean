import Kourovka1490.PowerBracket
import Kourovka1490.PowerDensity
import Kourovka1490.Diamond

/-!
# From a collected logarithm to the two-line bound

The remaining inputs are made explicit. They provide a filtered logarithm,
the graded transition rule, and a collection of the nonlinear logarithm into
brackets indexed by their used positions. No assertion of a logarithm for an
arbitrary finite group is made here.
-/

namespace Kourovka1490.Power

open Finset Diamond

variable {p : ℕ} {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

/-- The convention of the ordinary proof. -/
def comm (h g : G) := h⁻¹ * (g⁻¹ * h * g)

/-- Successive right conjugates in increasing order. -/
def normProduct (g c : G) : ℕ → G
  | 0 => 1
  | n+1 => c * (g⁻¹ * normProduct g c n * g)

theorem comm_power (h g : G) (n : ℕ) :
    comm h (g^n) = normProduct g (comm h g) n := by
  induction n with
  | zero => simp [comm, normProduct]
  | succ n ih =>
    rw [pow_succ, normProduct, ← ih]
    unfold comm
    group

theorem normProduct_eq_one (h : G) {g : G} (hg : g^p = 1) :
    normProduct g (comm h g) p = 1 := by
  rw [← comm_power, hg]
  simp [comm]

/-- An individual nonlinear word in a collected logarithm. -/
structure Term (F : Filtration p A) (D : A →+ A) (v : A) where
  leaves : List ℕ
  cols : List (List ℕ)
  z : A
  coeffMap : A →+ A
  word : F.Word D v leaves z
  used : ∀ bs ∈ cols, bs ≠ []
  many : 2 ≤ leaves.length
  perm : leaves.Perm cols.flatten

def Term.contribution {F : Filtration p A} {D : A →+ A} {v : A} (w : Term F D v) : A :=
  ordered w.cols p • w.coeffMap w.z

def Collected (F : Filtration p A) (D : A →+ A) (v r : A) : Prop :=
  ∃ (m : ℕ) (t : Fin m → Term F D v),
    r = (∑ i ∈ range p, orbit D v i) + ∑ i, (t i).contribution

theorem collected_eq (hp : p.Prime) (F : Filtration p A) {D : A →+ A}
    (hD : F.Raises D) (hT : ∀ w, orbit D w p = w)
    {v r : A} (hc : Collected F D v r) :
    r = p • v + iter D v (p-1) := by
  obtain ⟨m,t,he⟩ := hc
  have hzero : ∑ i, (t i).contribution = 0 := by
    apply sum_eq_zero
    intro i _
    exact F.bracket_zero D hp hD hT (t i).word (t i).cols (t i).used (t i).many
      (t i).perm (t i).coeffMap
  rw [he, hzero, add_zero]
  exact linear_sum hp D v (F.nil D hD v) (kill_image hp D (F.nil D hD) hT v)

variable {L : Type*} [LieRing L]

/-- Induct through the additive filtration to compute the projection of the
last difference in the graded Lie ring. -/
theorem project_iter (F : Filtration p A) (D : A →+ A) (hD : F.Raises D)
    (v : A) (X Y : L) (proj : ℕ → A → L)
    (hbase : proj 2 v = ⁅Y,X⁆)
    (hstep : ∀ i, 2 ≤ i → i ≤ p → ∀ w ∈ F.layer i,
      proj (i+1) (D w) = ⁅proj i w,X⁆) (n : ℕ) (hn : n < p) :
    proj (2+n) (iter D v n) = E X Y (n+1) := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    rw [iter_eq, Function.iterate_succ_apply', ← iter_eq]
    change proj (2+n+1) (D (iter D v n)) = _
    rw [hstep (2+n) (by omega) (by omega) _ (F.iter_mem D hD v n),
      ih (by omega), E_step X Y (n+1)]

variable [Fact p.Prime] [LieAlgebra (ZMod p) L]

/-- Data from the filtered logarithm. Only the restriction of log to the
derived subgroup enters the formulas below. The functions proj are evaluated
on their respective layers. -/
structure LogData (π : Plane G p) (A : Type*) [AddCommGroup A] (X Y : L) where
  F : Filtration p A
  h : G
  log : G → A
  log_one : log 1 = 0
  D : G → A →+ A
  raises : ∀ g, F.Raises (D g)
  period : ∀ g, g^p = 1 → ∀ w, orbit (D g) w p = w
  expansion : ∀ g, g^p = 1 → Collected F (D g) (log (comm h g))
    (log (normProduct g (comm h g) p))
  torsion : ∀ w ∈ F.layer 3, p • w = 0
  same : ∀ g k, π.u g = 1 → π.u k = 1 →
    log (comm h g) - log (comm h k) ∈ F.layer 3
  proj : ℕ → A → L
  initial : ∀ g, π.u g = 1 → proj 2 (log (comm h g)) = ⁅Y,X + π.v g • Y⁆
  transition : ∀ g, π.u g = 1 → ∀ i, 2 ≤ i → i ≤ p → ∀ w ∈ F.layer i,
    proj (i+1) (D g w) = ⁅proj i w,X + π.v g • Y⁆

namespace LogData

variable {π : Plane G p} {X Y : L} (B : LogData π A X Y)

theorem norm_zero (g : G) (hg : g^p = 1) :
    p • B.log (comm B.h g) + iter (B.D g) (B.log (comm B.h g)) (p-1) = 0 := by
  have h := collected_eq (Fact.out : p.Prime) B.F (B.raises g) (B.period g hg)
    (B.expansion g hg)
  rw [normProduct_eq_one B.h hg, B.log_one] at h
  exact h.symm

theorem last (g : G) (hu : π.u g = 1) :
    B.proj (2+(p-1)) (iter (B.D g) (B.log (comm B.h g)) (p-1)) =
      E (X + π.v g • Y) Y p := by
  have hp := (Fact.out : p.Prime).pos
  have e := project_iter B.F (B.D g) (B.raises g) (B.log (comm B.h g))
    (X + π.v g • Y) Y B.proj (B.initial g hu) (B.transition g hu) (p-1) (by omega)
  rwa [Nat.sub_add_cancel hp] at e

include B in
theorem equal_last (g k : G) (hg : g^p = 1) (hk : k^p = 1)
    (hu : π.u g = 1) (hv : π.u k = 1) :
    E (X + π.v g • Y) Y p = E (X + π.v k • Y) Y p := by
  have he := B.torsion _ (B.same g k hu hv)
  rw [smul_sub, sub_eq_zero] at he
  have h := B.norm_zero g hg
  rw [he] at h
  rw [← B.last g hu, ← B.last k hv]
  exact congrArg _ (add_left_cancel (h.trans (B.norm_zero k hk).symm))

include B in
theorem density_bound [Finite G]
    (hi : Function.Injective (fun s : ZMod p => E (X+s • Y) Y p)) :
    p * Nat.card {g : G // g^p = 1} ≤ 2 * Nat.card G := by
  classical
  letI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply density_of_unique π
  intro g k hg hk hu hv
  exact hi (B.equal_last g k hg hk hu hv)

end LogData

end Kourovka1490.Power

import K1252.Transfer
import K1252.FiberBalance
import K1252.FiberLength
import K1252.Small
import K1252.PeriodicTower
import K1252.HollandRegular
import K1252.Free

/-!
The algebraic descent from the order-theoretic boundary lemma.
The hypothesis Boundary below is explicit. It is the analytic and
approximation part of the proof, independent of term substitutions.
-/
set_option autoImplicit false
noncomputable section
namespace K1252
open K1252.Fiber
variable {ι κ D : Type} [LinearOrder D]

def GoodLift {Y : κ → Perm D} {p : D} (U : Tree Y p) (P : PointTest κ) : Prop :=
  ∃ (_ : LinearOrder (FreeGroup U.Basis)) (_ : MulRightMono (FreeGroup U.Basis))
    (_ : MulLeftMono (FreeGroup U.Basis)),
    ∀ z, P (block Y (U.extend (letterAction U.Basis))) z

def BadLift {Y : κ → Perm D} {p : D} (U : Tree Y p) (P : PointTest κ) : Prop :=
  ∃ (B : Type) (_ : LinearOrder B) (A : U.Basis → Perm B) (x : B), ¬U.descend P A x

def PassTowers (P : PointTest κ) : Prop :=
  ∀ (d : ℕ) (Y : κ → Perm (Periodic.C d)), (∀ i, Periodic.W d (Y i)) → ∀ p, P Y p

/-- A bounded test passing on the finite towers and failing on a regular
action has two refinements of the same orbit on opposite sides of the test.
The good refinement uses a two-sided order on the stabilizer. -/
def Boundary : Prop :=
  ∀ {κ : Type} [Finite κ] [Nontrivial κ] {L : ℕ} {P : PointTest κ},
    2 ≤ L → LocalAt L P → PassTowers P →
    ∀ {B : Type} [LinearOrder B] (A : κ → Perm B), Regular A → ∀ x, ¬P A x →
    ∃ (D : Type) (_ : LinearOrder D) (Y : κ → Perm D) (p : D),
      Function.Surjective (walk Y p) ∧ (∀ v, ∃ i, act v (Y i) ≠ v) ∧
      ∀ U : Tree Y p, AtMostTwo U.Basis ∧ GoodLift U P ∧ BadLift U P

open Classical in
def measure (κ : Type) (L : ℕ) : ℕ := if AtMostTwo κ then L else L+1

theorem finite_of_two (h : AtMostTwo ι) : Finite ι := by
  cases subsingleton_or_nontrivial ι with
  | inl _ => infer_instance
  | inr _ =>
    obtain ⟨a,b,hne⟩ := exists_pair_ne ι
    let g : Bool → ι := fun c => if c then a else b
    apply Finite.of_surjective g
    intro c
    by_cases eq : a = c
    · exact ⟨true,eq⟩
    · exact ⟨false,h _ _ _ hne eq⟩

theorem choose_tree {Y : κ → Perm D} {p : D} (R : Tree Y p)
    (hn : ∀ v, ∃ i, act v (Y i) ≠ v) (hr : ∀ U : Tree Y p, AtMostTwo U.Basis)
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ (U : Tree Y p) (M : ℕ), U.Shortens L M ∧ measure U.Basis M < measure κ L := by
  by_cases hi : AtMostTwo κ
  · obtain ⟨U,hu,hv⟩ := R.exists_separated hi (hr R) hn
    refine ⟨U,L-1,⟨by omega,?_⟩,?_⟩
    · intro v w he hw
      exact U.read_shorter (hr U) hu hv (L-1) v w he (by omega)
    · simp only [measure, if_pos (hr U), if_pos hi]; omega
  · refine ⟨R,L,⟨by omega,?_⟩,?_⟩
    · intro v w _ hw
      exact Or.inl ((R.read_length_le v w).trans hw)
    · simp [measure, hi, hr R]

/-- Induct simultaneously over arbitrary finite alphabets and every valid
test of the given complexity. The only rank-preserving step shortens words. -/
theorem reverse_bounded (boundary : Boundary) (m : ℕ) :
    ∀ {ι κ : Type} [Finite ι] [Finite κ] {L : ℕ} {P : PointTest κ}
      {T : κ → Term ι} {S : ι → Term κ}, measure κ L = m →
      Split T S → Nonempty (ι ≃ κ) → LocalAt L P → Tests T S P → Split S T := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ι κ fi fk L P T S hm h he hl ht
    apply split_of_regular
    intro B _ A ha
    apply (ht A).mpr
    intro x
    by_contra fail
    have nb : ¬(Subsingleton κ ∨ L ≤ 1) :=
      fun hsmall => fail (small_pass h he ht hl hsmall A x)
    haveI : Nontrivial κ := not_subsingleton_iff_nontrivial.mp (fun k => nb (.inl k))
    have ge : 2 ≤ L := Nat.lt_of_not_ge (fun k => nb (.inr k))
    have hw : PassTowers P := fun d Z hz =>
      (ht Z).mp (Periodic.reverse_of_equiv h he d Z hz)
    obtain ⟨D, ord, Y, p, hy, hn, lifts⟩ := boundary ge hl hw A ha x fail
    obtain ⟨U,M,hs,hm'⟩ := choose_tree (Tree.of_transitive hy) hn (fun R => (lifts R).1) ge
    obtain ⟨hu,⟨o, r, l, good⟩, C, co, Z, b, bad⟩ := lifts U
    let X := run S Y
    have hy' : run T X = Y := project_reverse _ ((ht _).mpr good)
    have hx : Function.Surjective (walk X p) := by
      intro v
      apply reachable_of_term T X p v
      rw [hy']
      exact hy v
    let R := Tree.of_transitive hx
    have split' : Split (R.induced U T) (U.induced R S) := R.split_induced U h hy'
    have eq' := balance (K := U.Basis) split' ((R.reverse_extend_iff U h hy' (letterAction U.Basis)).mp ((ht _).mpr good))
    haveI : Finite U.Basis := finite_of_two hu
    haveI : Finite R.Basis := Finite.of_injective eq'.some eq'.some.injective
    have test' : Tests (R.induced U T) (U.induced R S) (U.descend P) := U.descend_tests R h hy' ht
    have rev : Split (U.induced R S) (R.induced U T) :=
      ih _ (hm'.trans_eq hm) rfl split' eq' (U.descend_local hl hs) test'
    exact bad ((test' Z).mp (rev Z) b)

theorem direct_finite_of_boundary (b : Boundary) (ι : Type) [Finite ι] : DirectFinite ι := by
  intro T S h
  obtain ⟨L,P,hl,ht⟩ := exists_test T S
  exact reverse_bounded b _ (L := L) rfl h ⟨Equiv.refl ι⟩ hl ht

theorem hopfian_of_boundary (b : Boundary) {ι G : Type} [Finite ι]
    [Group G] [Lattice G] [MulLeftMono G] [MulRightMono G]
    {x : ι → G} (hx : FreeOn x) : Hopfian G :=
  hopfian_of_directFinite hx (direct_finite_of_boundary b ι)

end K1252

#print axioms K1252.hopfian_of_boundary

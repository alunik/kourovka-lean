import K937.TowerBase

/-!
# Choosing the precision and assembling the tower

At each level, first bound the precision needed to distinguish the action
on integral elements. Then take the maximum with the previous level's
precision and the lower bound prescribed by the index. This determines
how accurate the next transition must be.
-/

namespace K937.Stages

variable {F : DV} {H E : Type} [Group H] [Group E]

/-- An automorphism that moves a field element also moves an integral one. -/
private theorem witness (A : Act F H) (g : H) :
    ∃ x : F.K, F.Ge x 0 ∧ (g ≠ 1 → A.ρ g x - x ≠ 0) := by
  by_cases hg : g = 1
  · exact ⟨0, F.ge_zero _, fun h => (h hg).elim⟩
  obtain ⟨x, hx⟩ : ∃ x : F.K, A.ρ g x ≠ x := by
    by_contra! h
    apply hg
    apply A.inj
    rw [map_one]
    exact RingEquiv.ext h
  by_cases hv : 0 ≤ F.v x
  · exact ⟨x, Or.inr hv, fun _ => sub_ne_zero.mpr hx⟩
  have hn : x ≠ 0 := by
    intro h
    exact hx (by rw [h, map_zero])
  refine ⟨x⁻¹, Or.inr (by rw [F.inv hn]; omega), fun _ => sub_ne_zero.mpr ?_⟩
  rwa [map_inv₀, Ne, inv_inj]

/-- A single precision distinguishes all nonidentity elements of the
finite group. We may impose any additional lower bound on it. -/
private theorem precision [Finite H] (A : Act F H) (lo : ℤ) :
    ∃ r : ℤ, lo ≤ r ∧ ∀ g : H, g ≠ 1 →
      ∃ x : F.K, F.Ge x 0 ∧ ¬ F.Ge (A.ρ g x - x) r := by
  choose w hw hn using witness A
  obtain ⟨u, hu⟩ :=
    (Set.finite_range (fun g : H => F.v (A.ρ g (w g) - w g))).bddAbove
  refine ⟨max lo (u+1), le_max_left _ _, fun g hg => ⟨w g, hw g, ?_⟩⟩
  intro h
  have hle : F.v (A.ρ g (w g) - w g) ≤ u := hu ⟨g, rfl⟩
  have := h.resolve_left (hn g hg)
  omega

/-- The required output of a single extension step. -/
def CanLift (A : Act F H) (p : E →* H) (r : ℤ) : Prop :=
  ∃ (L : DV) (B : Act L E) (N : L.K →*₀ F.K),
    (∀ x, x ≠ 0 → F.v (N x) = L.v x) ∧
    (∀ g x, N (B.ρ g x) = A.ρ (p g) (N x)) ∧
    (∀ x y, L.Ge x (-r) → L.Ge y (-r) → F.Ge (N (x+y) - (N x + N y)) r)

/-- At a repeated quotient we can keep the field and take the identity norm. -/
theorem repeatLift (A : Act F H) (p : E →* H) (hk : Nat.card p.ker = 1)
    (r : ℤ) : CanLift A p r := by
  have hi : Function.Injective p := by
    have := (Nat.card_eq_one_iff_unique.mp hk).1
    apply (injective_iff_map_eq_one p).mpr
    intro g hg
    exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : p.ker) 1)
  let B : Act F E := {
    ρ := A.ρ.comp p
    iso := fun g => A.iso (p g)
    inj := A.inj.comp hi
  }
  refine ⟨F, B, MonoidWithZeroHom.id F.K, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro x y _ _
  exact Or.inl (sub_self (x+y))

variable {P : Type} [Group P] [TopologicalSpace P]

private structure Stage (c : Chain P) (n : ℕ) where
  D : DV
  A : Act D (c.H n)
  r : ℤ
  pos : n + 1 ≤ r
  detect : ∀ g, g ≠ 1 → ∃ x, D.Ge x 0 ∧ ¬ D.Ge (A.ρ g x - x) r

private def Next {c : Chain P} {n : ℕ} (s : Stage c n) (t : Stage c (n+1)) : Prop :=
  s.r ≤ t.r ∧ ∃ N : t.D.K →*₀ s.D.K,
    (∀ x, x ≠ 0 → s.D.v (N x) = t.D.v x) ∧
    (∀ g x, N (t.A.ρ g x) = s.A.ρ (c.step n g) (N x)) ∧
    (∀ x y, t.D.Ge x (-s.r) → t.D.Ge y (-s.r) →
      s.D.Ge (N (x+y) - (N x + N y)) s.r)

/-- Build a coherent sequence by dependent recursion. The norm maps are
chosen after the sequence of fields and precisions has been fixed. -/
theorem assemble (c : Chain P) (D : DV)
    (lift : ∀ n (F : DV) (A : Act F (c.H n)) (r : ℤ), 1 ≤ r → CanLift A (c.step n) r) :
    Nonempty (Tower c) := by
  let A₀ : Act D (c.H 0) := {
    ρ := 1
    iso := fun _ _ => rfl
    inj := fun _ _ _ => Subsingleton.elim _ _
  }
  let init : Stage c 0 := {
    D := D
    A := A₀
    r := 1
    pos := by simp
    detect := fun g hg => (hg (Subsingleton.elim g 1)).elim
  }
  have succ (n : ℕ) (s : Stage c n) : ∃ t : Stage c (n+1), Next s t := by
    have hp := s.pos
    obtain ⟨L, B, N, hi, he, ha⟩ := lift n s.D s.A s.r (by omega)
    obtain ⟨r, hr, hd⟩ := precision B (max s.r ((↑(n+1) : ℤ) + 1))
    obtain ⟨hprev, hpos⟩ := max_le_iff.mp hr
    exact ⟨⟨L, B, r, hpos, hd⟩, hprev, N, hi, he, ha⟩
  let S : ∀ n, Stage c n := Nat.rec (motive := Stage c) init (fun n s => (succ n s).choose)
  have hS (n : ℕ) : Next (S n) (S (n+1)) := (succ n (S n)).choose_spec
  choose N hi he ha using fun n => (hS n).2
  exact ⟨{
    D := fun n => (S n).D
    A := fun n => (S n).A
    r := fun n => (S n).r
    pos := fun n => (S n).pos
    mono := monotone_nat_of_le_succ (fun n => (hS n).1)
    N := N
    iso := hi
    equiv := he
    approx := ha
    detect := fun n => (S n).detect
  }⟩

end K937.Stages

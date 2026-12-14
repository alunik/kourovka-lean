import Mathlib

/-!
# Closed torsion-free locally nilpotent groups

Closedness asks for an embedding of a finitely generated group from an extension,
fixing the specified finite list of parameters wherever they occur in the group.
-/

namespace K814

/-- Torsion-free locally nilpotent groups. -/
def LN (G : Type) [Group G] : Prop :=
  IsMulTorsionFree G ∧ ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- The finite-parameter embedding property for torsion-free locally nilpotent groups. -/
def Closed (G : Type) [Group G] : Prop :=
  LN G ∧ ∀ {W : Type} [Group W], LN W → ∀ (f : G →* W), Function.Injective f →
    ∀ (B : Subgroup W), B.FG → ∀ (S : Set G), S.Finite →
    ∃ i : B →* G, Function.Injective i ∧ ∀ x ∈ S, ∀ u : B, f x = u.val → i u = x

variable {G H : Type} [Group G] [Group H]

/-- A finitely generated group embedding into an LN group is nilpotent. -/
theorem LN.nilpotent_of_injective (h : LN H) (f : G →* H) (hf : Function.Injective f)
    (hG : Group.FG G) : Group.IsNilpotent G := by
  let : Group.FG G := hG
  apply (Group.isNilpotent_congr (MonoidHom.ofInjective (f := f) hf)).mpr
  exact h.2 f.range (Group.fg_of_surjective f.rangeRestrict_surjective)

/-- Pull local nilpotence and torsion freeness back along an embedding. -/
theorem LN.of_injective (h : LN H) (f : G →* H) (hf : Function.Injective f) : LN G := by
  let : IsMulTorsionFree H := h.1
  refine ⟨Function.Injective.isMulTorsionFree f hf, ?_⟩
  intro B hB
  exact h.nilpotent_of_injective (f.comp B.subtype) (hf.comp B.subtype_injective) hB

theorem Closed.transfer (h : Closed G) (e : G ≃* H) : Closed H := by
  refine ⟨h.1.of_injective e.symm.toMonoidHom e.symm.injective, ?_⟩
  intro W _ hW f hf B hB S hS
  obtain ⟨i, hi, hfix⟩ := h.2 hW (f.comp e.toMonoidHom) (hf.comp e.injective)
    B hB (e ⁻¹' S) (hS.preimage e.injective.injOn)
  refine ⟨e.toMonoidHom.comp i, e.injective.comp hi, ?_⟩
  intro x hx u hu
  have hx' : e.symm x ∈ e ⁻¹' S := by simpa using hx
  have hu' : (f.comp e.toMonoidHom) (e.symm x) = u.val := by simpa using hu
  change e (i u) = x
  rw [hfix _ hx' u hu', e.apply_symm_apply]

section Union

variable {P : Type} [Group P]

/-- Every finite set in a nonempty directed union lies in a single stage. -/
theorem finite_stage (C : Set (Subgroup P)) (hne : C.Nonempty) (hd : DirectedOn (· ≤ ·) C)
    (S : Set ↥(sSup C)) (hS : S.Finite) :
    ∃ A ∈ C, ∀ x ∈ S, x.val ∈ A := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, hA, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨A, hA, hSA⟩ := ih
    obtain ⟨B, hB, hx⟩ := (Subgroup.mem_sSup_of_directedOn hne hd).mp x.property
    obtain ⟨L, hL, hAL, hBL⟩ := hd A hA B hB
    refine ⟨L, hL, ?_⟩
    rw [Set.forall_mem_insert]
    exact ⟨hBL hx, fun y hy => hAL (hSA y hy)⟩

theorem ln_union (C : Set (Subgroup P)) (hne : C.Nonempty) (hd : DirectedOn (· ≤ ·) C)
    (hc : ∀ H ∈ C, LN H) : LN ↥(sSup C) := by
  constructor
  · constructor
    intro n hn a b hab heq
    obtain ⟨A, hA, h⟩ := finite_stage C hne hd {a, b} (by simp)
    let i : A →* ↥(sSup C) := Subgroup.inclusion (le_sSup hA)
    have hi : Function.Injective i := Subgroup.inclusion_injective (le_sSup hA)
    let a' : A := ⟨a.val, h a (by simp)⟩
    let b' : A := ⟨b.val, h b (by simp)⟩
    let : IsMulTorsionFree A := (hc A hA).1
    change i a' = i b'
    apply congrArg i
    apply eq_of_pow_eq_pow_of_commute hn
    · show a' * b' = b' * a'
      apply hi
      rw [map_mul, map_mul]
      exact hab
    · apply hi
      rw [map_pow, map_pow]
      exact heq
  · intro B hB
    obtain ⟨S, hcl, hS⟩ := (Subgroup.fg_iff B).mp hB
    obtain ⟨A, hA, h⟩ := finite_stage C hne hd S hS
    have hBA : B ≤ A.comap (sSup C).subtype := by
      rw [← hcl]
      exact (Subgroup.closure_le _).mpr fun x hx => h x hx
    let j : B →* A :=
      ((sSup C).subtype.comp B.subtype).codRestrict A (fun x => hBA x.property)
    refine (hc A hA).nilpotent_of_injective j ?_ hB
    intro a b he
    have hv := congrArg A.subtype he
    exact Subtype.ext (Subtype.ext hv)

/-- A finite embedding problem for the union is already one for a single stage. -/
theorem closed_union (C : Set (Subgroup P)) (hne : C.Nonempty) (hd : DirectedOn (· ≤ ·) C)
    (hc : ∀ H ∈ C, Closed H) : Closed ↥(sSup C) := by
  refine ⟨ln_union C hne hd (fun A hA => (hc A hA).1), ?_⟩
  intro W _ hW f hf B hB S hS
  obtain ⟨A, hA, h⟩ := finite_stage C hne hd S hS
  let j : A →* ↥(sSup C) := Subgroup.inclusion (le_sSup hA)
  have hj : Function.Injective j := Subgroup.inclusion_injective (le_sSup hA)
  obtain ⟨i, hi, hfix⟩ := (hc A hA).2 hW (f.comp j) (hf.comp hj) B hB
    (j ⁻¹' S) (hS.preimage hj.injOn)
  refine ⟨j.comp i, hj.comp hi, ?_⟩
  intro x hx u hu
  let y : A := ⟨x.val, h x hx⟩
  exact congrArg j (hfix y hx u hu)

end Union

/-- The free group on two finite lists of letters encodes words in parameters
and variables. A finite system specifies which words must equal 1 and which
must differ from 1. -/
def RealizesWords {p n : ℕ} (a : Fin p → G) (b : Fin n → G)
    (E I : Finset (FreeGroup (Fin p ⊕ Fin n))) : Prop :=
  (∀ w ∈ E, FreeGroup.lift (Sum.elim a b) w = 1) ∧
  (∀ w ∈ I, FreeGroup.lift (Sum.elim a b) w ≠ 1)

/-- Every finite system of group equations and inequations with parameters
solvable in an LN extension is solvable in the original group. -/
def ExistentiallyClosed (G : Type) [Group G] : Prop :=
  LN G ∧ ∀ {W : Type} [Group W], LN W → ∀ (f : G →* W), Function.Injective f →
    ∀ {p n : ℕ} (a : Fin p → G) (E I : Finset (FreeGroup (Fin p ⊕ Fin n))),
      (∃ b : Fin n → W, RealizesWords (f ∘ a) b E I) →
      ∃ b : Fin n → G, RealizesWords a b E I

/-- Closedness even lets one tuple preserve the truth of every word equation
over a given finite parameter tuple. -/
theorem Closed.realize_word_type (h : Closed G) (hH : LN H) (f : G →* H)
    (hf : Function.Injective f) {p n : ℕ} (a : Fin p → G) (b : Fin n → H) :
    ∃ c : Fin n → G, ∀ w : FreeGroup (Fin p ⊕ Fin n),
      FreeGroup.lift (Sum.elim a c) w = 1 ↔
        FreeGroup.lift (Sum.elim (f ∘ a) b) w = 1 := by
  let q : FreeGroup (Fin p ⊕ Fin n) →* H := FreeGroup.lift (Sum.elim (f ∘ a) b)
  have hfg : q.range.FG := Group.fg_of_surjective q.rangeRestrict_surjective
  obtain ⟨i, hi, hfix⟩ := h.2 hH f hf q.range hfg (Set.range a) (Set.finite_range a)
  let c : Fin n → G := fun j => i (q.rangeRestrict (FreeGroup.of (.inr j)))
  refine ⟨c, fun w => ?_⟩
  have ev : i (q.rangeRestrict w) = FreeGroup.lift (Sum.elim a c) w := by
    apply FreeGroup.lift_unique (i.comp q.rangeRestrict)
    rintro (j | j)
    · apply hfix (a j) (Set.mem_range_self j)
      simp [q]
    · rfl
  calc
    _ ↔ i (q.rangeRestrict w) = i 1 := by rw [ev, map_one]
    _ ↔ q.rangeRestrict w = 1 := hi.eq_iff
    _ ↔ q w = 1 := Subtype.ext_iff

theorem Closed.existentiallyClosed (h : Closed G) : ExistentiallyClosed G := by
  refine ⟨h.1, ?_⟩
  rintro W _ hW f hf p n a E I ⟨b, hb⟩
  obtain ⟨c, hc⟩ := h.realize_word_type hW f hf a b
  exact ⟨c, fun w hw => (hc w).mpr (hb.1 w hw), fun w hw he => hb.2 w hw ((hc w).mp he)⟩

end K814

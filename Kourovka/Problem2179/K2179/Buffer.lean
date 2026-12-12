import K2179.LocalStep
import K2179.Barriers
import K2179.Unsplit

/-! From the real trajectory estimates and finite clipped words to the
separation and template hypotheses of the recursive program. -/
namespace K2179.Buffer
open K2179.Sep K2179.Letters K2179.Barriers
open K2179.Insert (Pair Valid)
noncomputable section

theorem same_side {q : Pair} (hq : Valid q) (x : Bits) :
    Split.LeftAddress (q false x) ↔ Split.LeftAddress x := by
  have h := Split.tag_liftPoint (Split.descend_preserves hq) x
  change Split.LeftAddress (Split.lift (Split.descend_preserves hq) false x) ↔ _ at h
  rwa [Split.lift_descend hq] at h

theorem same_value {q r : Pair} (hq : Valid q) (hr : Valid r) {x : Bits}
    (h : Split.value (q false x) = Split.value (r false x)) : q false x = r false x :=
  Split.address_ext (Split.project_eq.mpr h) ((same_side hq x).trans (same_side hr x).symm)

variable {C : Type}

def Independent (F : C → Pair → Pair) (b : C) : Prop :=
  ∀ c x, (∀ q, Valid q → F c q false x = F b q false x) ∨
    (∀ q r, Valid q → Valid r →
      F b q false x = F b r false x ∧ F c q false x = F c r false x)

theorem constant {F : C → Pair → Pair} (b : C)
    (h : ∀ c q, Valid q → F c q = F b Insert.blank) : Independent F b :=
  fun c _ => Or.inl fun q hq => by rw [h c q hq,h b q hq]

/-- The two independent variables are injected into distinct coordinates
of the real action. The output chart may be in either orientation. -/
theorem insulated {α ι P : Type} {T : ι → Tile} {A : (ι → P) → α → Line}
    {w : List α} {s₀ : ι → P} {M H L D : ℝ} (u : Setup T A w s₀ M H L D)
    {F : C → Pair → Pair} (b : C) (hf : ∀ c q, Valid q → Valid (F c q))
    (i : ι) (s : C → Pair → ι → P)
    (storage : ∀ c q, Valid q → s c q i = s b q i)
    (others : ∀ c q r, Valid q → Valid r → ∀ j, j ≠ i → s c q j = s c r j)
    (J : Line) (n : ℕ) (input output : ℝ → ℝ) (inj : Function.Injective output)
    (agrees : ∀ c q, Valid q → ∀ x,
      output (Split.value (F c q false x)) =
        corrected J (eval (A (s c q)) w) n (input (Split.value x))) :
    Independent F b := by
  intro c x
  let y := input (Split.value x)
  have eq (a d : C) (q r : Pair) (hq : Valid q) (hr : Valid r)
      (e : SameTrace (A (s a q)) (A (s d r)) w y) :
      F a q false x = F d r false x := by
    apply same_value (hf _ _ hq) (hf _ _ hr)
    apply inj
    rw [agrees a q hq, agrees d r hr]
    exact e.corrected_eq _ _
  by_cases h : Near (T i) D y
  · exact Or.inl fun q hq => eq c b q q hq hq (u.near h (storage _ _ hq))
  · exact Or.inr fun q r hq hr =>
      ⟨eq b b q r hq hr (u.away h (others _ _ _ hq hr)),
       eq c c q r hq hr (u.away h (others _ _ _ hq hr))⟩

/-- Finite-state and dense-prefix hypotheses are stable under evaluating
a full clipped word and then restricting to a tile. -/
theorem residual {T t : Bits → Bits} {u v : Word} (h : Reads T u v t)
    (fs : FiniteState T) (dp : DensePatches T) : FiniteState t ∧ DensePatches t := by
  have e : t = Restrict.strip v.length ∘ T ∘ front u := by
    funext x
    simp only [Function.comp_apply,h x,Restrict.strip_front]
  exact ⟨e.symm ▸ (Restrict.finite_strip _).comp (fs.comp (Restrict.finite_front u)),h.dense dp⟩

/-- A fixed finite-state substitution is a special case of an oracle
family with no requests. -/
theorem specialize_const {q : Pair} (hq : Valid q) (fs : FiniteState (q false))
    (dp : DensePatches (q false)) : Bridge.Admissible (fun _ => q) := by
  have iv : Function.LeftInverse (q true) (q false) := hq.undo false
  have vi : Function.RightInverse (q true) (q false) := hq.undo true
  have fp : ∀ b, FiniteState (q b) := by
    rintro (_|_)
    · exact fs
    · exact fs.inverse iv vi (continuous_valid hq true)
  have hp : Insert.Patches q := by
    intro b
    apply (Postcompose.dense_iff _ _).mp
    cases b
    · exact dp
    · exact dp.inverse iv vi (continuous_valid hq false)
  refine ⟨Insert.const_family hq hp,fun b => ⟨fp b,fun _ => ∅,?_,?_,?_⟩⟩
  · exact fun _ => Wandering.finite_regular Set.finite_empty
  · intro _ _ h
    contradiction
  · exact fun _ _ _ => rfl

theorem regular_run (w : List Letter) {q : Pair} (hq : Valid q)
    (fs : FiniteState (q false)) (dp : DensePatches (q false)) :
    FiniteState (run w hq) ∧ DensePatches (run w hq) := by
  induction w with
  | nil => exact ⟨Template.unit.finite,Template.unit.dense⟩
  | cons l w ih =>
    let r : Letter := ⟨_,l.ok.substitute (specialize_const hq fs dp)⟩
    exact ⟨r.base.finite.comp ih.1, r.base.dense.comp ih.2⟩

def targets {τ : Type} (b : C) (F : τ → C → Pair → Pair) (W : τ → C → List Letter)
    (u v : τ → C → Word) (valid : ∀ t c q, Valid q → Valid (F t c q))
    (clip : ∀ t c q (hq : Valid q), Reads (run (W t c) hq) (u t c) (v t c) (F t c q false))
    (ind : ∀ t, Independent (F t) b) : Targets τ C where
  base := b
  H := F
  W t := W t b
  u t := u t b
  v t := v t b
  valid := valid
  baseline t q hq := clip t b q hq
  rational t c q hq fs dp :=
    residual (clip t c q hq) (regular_run _ hq fs dp).1 (regular_run _ hq fs dp).2
  disjoint := ind

#print axioms insulated
#print axioms regular_run
#print axioms targets
end
end K2179.Buffer

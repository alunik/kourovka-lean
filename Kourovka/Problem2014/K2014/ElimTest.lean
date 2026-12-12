import K2014.Tag

namespace K2014.Elim

variable {F H : Type} [Group F] [Group H] {s : ℕ → F} {u : Edge → F}

/-- At each stage the kept tags describe the allowed factors of the normal word. -/
def keepR : Tag → Prop
  | .r e => ¬ Cross e
  | _ => True

def keepB : Tag → Prop
  | .a f e => ¬ Cross f → ¬ Cross e
  | i => keepR i

def keepH : Tag → Prop
  | .a e f => Cross e → Cross f
  | i => keepR i

/-- Two evaluations which can separate one tag while agreeing on the word. -/
def Separates (s : ℕ → F) (u : Edge → F) (w : F) (P : Tag → Prop) (i : Tag) : Prop :=
  ∃ (A : Type) (_ : Group A) (p q : F →* A), p w = q w ∧
    p (term s u i) ≠ q (term s u i) ∧
    ∀ j, P j → j ≠ i → p (term s u j) = q (term s u j)

theorem agree {w : F} (hw : w ∈ innerLetters s u) (p q : F →* H)
    (hs : ∀ i, p (s i) = q (s i)) (hu : ∀ e, ¬ Cross e → p (u e) = q (u e)) :
    p w = q w := by
  unfold innerLetters at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨e, he, rfl⟩
    · exact hs i
    · exact hu e he
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, map_inv, hx]

theorem map_cm (p : F →* H) (x y : F) : p (cm x y) = cm (p x) (p y) := by
  simp [cm]

@[local simp] theorem cm1 (x : F) : cm x 1 = 1 := by simp [cm]
@[local simp] theorem onecm (x : F) : cm 1 x = 1 := by simp [cm]
@[local simp] theorem selfCube (x : F) : cm (x ^ 3) x = 1 := by unfold cm; group

theorem inv_nontriv {x y : F} (h : cm x y ≠ 1) : cm x⁻¹ y ≠ 1 := by
  intro h'
  apply h
  calc
    cm x y = x * (cm x⁻¹ y)⁻¹ * x⁻¹ := by unfold cm; group
    _ = 1 := by simp [h']

def ends (e : Edge) (x y : H) (i : ℕ) : H :=
  if i = e.val.1 then x else if i = e.val.2 then y else 1

theorem selectEnds (e g : Edge) (x y : H) :
    cm (ends e x y g.val.1) (ends e x y g.val.2) = if g = e then cm x y else 1 := by
  have eg := e.property
  have gg := g.property
  by_cases eq : g = e
  · subst g
    simp [ends, ne_of_gt eg]
  rw [ite_eq_right eq]
  by_cases h : g.val.1 = e.val.1
  · have k : g.val.2 ≠ e.val.2 := fun k => eq (Subtype.ext (Prod.ext h k))
    have j : g.val.2 ≠ e.val.1 := by omega
    simp [ends, h, j, k]
  by_cases k : g.val.1 = e.val.2
  · have j : g.val.2 ≠ e.val.1 := by omega
    have m : g.val.2 ≠ e.val.2 := by omega
    simp [ends, k, j, m]
  simp [ends, h, k]

/-- Only the crossing relator indexed by e is detected in the cyclic subgroup of D. -/
theorem testR (t : Tests) (h : Raw s u) {w : F} (hw : w ∈ innerLetters s u)
    (e : Edge) (he : Cross e) : Separates s u w (fun _ => True) (.r e) := by
  obtain ⟨p, ps, pu⟩ := h.lift t.dl (fun _ => 1) (fun g => if g = e then t.Z else 1)
    (by intro i; simp)
  obtain ⟨q, qs, qu⟩ := h.lift t.dl (fun _ => 1) (fun _ => 1) (by intro i; simp)
  refine ⟨t.D, t.dg, p, q, agree hw p q (by intro i; rw [ps, qs]) ?_, ?_, ?_⟩
  · intro g hg
    have hge : g ≠ e := fun eq => hg (eq.symm ▸ he)
    simp [pu, qu, hge]
  · simpa [term, rel, map_cm, ps, qs, pu, qu] using t.zn
  · intro j _ hne
    cases j with
    | r g =>
      have hge : g ≠ e := fun eq => hne (congrArg Tag.r eq)
      simp [term, rel, map_cm, ps, qs, pu, qu, hge]
    | v g i => simp [term, map_cm, ps, qs]
    | a g k =>
      by_cases hge : g = e <;> by_cases hke : k = e <;>
        simp [term, rel, map_cm, ps, qs, pu, qu, hge, hke]

/-- In the exponent-three test group, varying a crossing letter detects the
commutator of an internal relator with that letter. -/
theorem testB (t : Tests) (h : Raw s u) {w : F} (hw : w ∈ innerLetters s u)
    (f e : Edge) (he : Cross e) : Separates s u w keepR (.a f e) := by
  obtain ⟨p, ps, pu⟩ := h.lift t.bl (ends f t.P t.Q) (fun g => if g = e then t.R else 1)
    (fun _ => t.bc _)
  obtain ⟨q, qs, qu⟩ := h.lift t.bl (ends f t.P t.Q) (fun _ => 1) (fun _ => t.bc _)
  refine ⟨t.B, t.bg, p, q, agree hw p q (by intro i; rw [ps, qs]) ?_, ?_, ?_⟩
  · intro g hg
    have hge : g ≠ e := fun eq => hg (eq.symm ▸ he)
    simp [pu, qu, hge]
  · have hh : cm (cm t.P t.Q)⁻¹ t.R ≠ 1 := inv_nontriv t.bn
    simpa [term, rel, map_cm, ps, qs, t.bc, selectEnds, pu, qu] using hh
  · intro j _ hne
    cases j with
    | r g => simp [term, rel, map_cm, ps, qs, t.bc]
    | v g i => simp [term, rel, map_cm, ps, qs, t.bc]
    | a g k =>
      by_cases hke : k = e
      · subst k
        have hgf : g ≠ f := fun eq => hne (congrArg (fun z => Tag.a z e) eq)
        simp [term, rel, map_cm, ps, qs, t.bc, selectEnds, hgf]
      · simp [term, map_cm, pu, qu, hke]

/-- The Heisenberg test detects the opposite orientation of a mixed pair,
after crossing relators and the first orientation have been removed. -/
theorem testH (t : Tests) (h : Raw s u) {w : F} (hw : w ∈ innerLetters s u)
    (e f : Edge) (he : Cross e) (hf : ¬ Cross f) : Separates s u w keepB (.a e f) := by
  have hfe : f ≠ e := fun eq => hf (eq.symm ▸ he)
  have hef := Ne.symm hfe
  obtain ⟨p, ps, pu⟩ := h.lift t.hl (fun _ => 1)
    (fun g => if g = e then t.h1 else if g = f then t.h2 else 1) (by intro i; simp)
  obtain ⟨q, qs, qu⟩ := h.lift t.hl (fun _ => 1)
    (fun g => if g = f then t.h2 else 1) (by intro i; simp)
  have hu : ∀ g, g ≠ e → p (u g) = q (u g) := by
    intro g hge
    simp [pu, qu, hge]
  refine ⟨t.H, t.hg, p, q, agree hw p q (by intro i; rw [ps, qs]) ?_, ?_, ?_⟩
  · intro g hg
    exact hu g (fun eq => hg (eq.symm ▸ he))
  · simpa [term, rel, map_cm, ps, qs, pu, qu, hfe, hef, t.hl.cube] using t.hc
  · intro j hj hne
    cases j with
    | r g =>
      have hge : g ≠ e := fun eq => (show ¬ Cross g from hj) (eq.symm ▸ he)
      simp [term, rel, map_cm, ps, qs, hu g hge]
    | v g i => simp [term, map_cm, ps, qs]
    | a g k =>
      by_cases hge : g = e
      · subst g
        have hkf : k ≠ f := fun eq => hne (congrArg (Tag.a e) eq)
        by_cases hke : k = e
        · subst k
          simp [term, rel, map_cm, ps, qs, pu, qu, hef]
        · simp [term, map_cm, pu, qu, hke, hkf]
      · by_cases hke : k = e
        · subst k
          have hgf : g ≠ f := by
            intro eq
            subst g
            exact hj hf he
          simp [term, rel, map_cm, ps, qs, pu, qu, hge, hgf]
        · simp [term, rel, map_cm, ps, qs, hu g hge, hu k hke]

end K2014.Elim

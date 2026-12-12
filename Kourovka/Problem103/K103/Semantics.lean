import K103.Statement

/-! Soundness of substitution and the canonical group of a basis. -/
set_option autoImplicit false
noncomputable section
universe u
namespace K103
variable {G H Y Z : Type u} [Group G] [Group H] {B : Basis Y} {D : Basis Z}

@[simp] theorem eval_coeff (c : Y → G) (v : ℕ → G) (y : Y) :
    evaluate c v (coeff y) = c y := by simp [evaluate, coeff]

@[simp] theorem eval_var (c : Y → G) (v : ℕ → G) (i : ℕ) :
    evaluate c v (varX i) = v i := by simp [evaluate, varX]

theorem eval_after (f : G →* H) (c : Y → G) (v : ℕ → G) (w : Word Y) :
    f (evaluate c v w) = evaluate (fun y => f (c y)) (fun i => f (v i)) w := by
  have e : f.comp (evaluate c v) = evaluate (fun y => f (c y)) (fun i => f (v i)) := by
    apply FreeGroup.ext_hom
    rintro (y | i) <;> simp [evaluate]
  exact DFunLike.congr_fun e w

theorem eval_embed (c : Y → G) (v : ℕ → G) (w : FreeGroup Y) :
    evaluate c v (embed w) = FreeGroup.lift c w := by
  have e : (evaluate c v).comp embed = FreeGroup.lift c := by
    apply FreeGroup.ext_hom
    intro y
    simp [embed]
  exact DFunLike.congr_fun e w

theorem sound (c : Y → G) (hc : ∀ v : ℕ → G, ∀ b ∈ B, evaluate c v b = 1)
    (v : ℕ → G) {w : Word Y} (hw : Derives B w) : evaluate c v w = 1 := by
  have h : Subgroup.normalClosure (instances B) ≤ (evaluate c v).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨b, hb, t, rfl⟩
    change evaluate c v (evaluate coeff t b) = 1
    rw [eval_after]
    simpa only [eval_coeff] using hc (fun i => evaluate c v (t i)) b hb
  exact h hw

abbrev TestGroup (A : Basis Y) := Word Y ⧸ Subgroup.normalClosure (instances A)
def project (A : Basis Y) : Word Y →* TestGroup A := QuotientGroup.mk' _

theorem project_iff (w : Word Y) : project B w = 1 ↔ Derives B w :=
  QuotientGroup.eq_one_iff w

theorem representatives {T : Type*} (c : T → TestGroup B) :
    ∃ p : T → Word Y, ∀ t, project B (p t) = c t :=
  Classical.axiomOfChoice (fun t => QuotientGroup.mk'_surjective _ (c t))

theorem universal (v : ℕ → TestGroup B) (b : Word Y) (hb : b ∈ B) :
    evaluate (fun y => project B (coeff y)) v b = 1 := by
  obtain ⟨p, hp⟩ := representatives v
  have h : Derives B (evaluate coeff p b) :=
    Subgroup.subset_normalClosure ⟨b, hb, p, rfl⟩
  have h' := (project_iff _).mpr h
  simpa only [eval_after, hp] using h'

theorem test_models (A : Basis Y) : Models A (TestGroup A) :=
  ⟨fun y => project A (coeff y), universal⟩

theorem consistent_iff : Consistent B ↔ HasNontrivial B := by
  constructor
  · intro h
    exact ⟨TestGroup B, inferInstance,
      ⟨project B (varX 0), 1, fun e => h ((project_iff _).mp e)⟩, test_models B⟩
  · rintro ⟨G, g, hn, c, hc⟩ h
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    exact ha (by simpa only [eval_var] using sound c hc (fun _ => a) h)

theorem models_joint : Models (joint B D) G ↔ Models B G ∧ Models D G := by
  constructor
  · rintro ⟨c, hc⟩
    constructor
    · refine ⟨fun y => c (.inl y), fun v b hb => ?_⟩
      simpa only [eval_after, eval_coeff, eval_var] using
        hc v _ (Or.inl ⟨b, hb, rfl⟩)
    · refine ⟨fun z => c (.inr z), fun v d hd => ?_⟩
      simpa only [eval_after, eval_coeff, eval_var] using
        hc v _ (Or.inr ⟨d, hd, rfl⟩)
  · rintro ⟨⟨c, hc⟩, ⟨e, he⟩⟩
    refine ⟨Sum.elim c e, ?_⟩
    rintro v _ (⟨b, hb, rfl⟩ | ⟨d, hd, rfl⟩)
    · simpa only [eval_after, eval_coeff, eval_var, Sum.elim_inl] using hc v b hb
    · simpa only [eval_after, eval_coeff, eval_var, Sum.elim_inr] using he v d hd

end K103

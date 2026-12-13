import K419.Restricted
import K419.Shift
import K419.Countable
import K419.Conjugacy

/-! Baer's question, Kourovka 4.19. All locally finite groups occur as
direct factors under the isomorphism alternative. -/

namespace K419
universe u

theorem realization {Q : Type u} [Group Q] (hq : LF Q) :
    LF (supportGroup Q) ∧ LS (supportGroup Q) ∧ LF (Q × supportGroup Q) ∧
    (∃ U : Subgroup (Q × supportGroup Q), MLS U) ∧
    (∀ U : Subgroup (Q × supportGroup Q), MLS U → Nonempty (U ≃* supportGroup Q)) ∧
    IsoCondition (Q × supportGroup Q) := by
  obtain ⟨hr, hs⟩ := restrictedLocal hq
  have hm : ∀ U : Subgroup (Q × supportGroup Q), MLS U → Nonempty (U ≃* supportGroup Q) := by
    intro U hu
    obtain ⟨M, hM, ⟨e⟩⟩ := productForm hs hu
    exact ⟨e.trans (absorb (Q := Q) ⟨M, hM⟩)⟩
  refine ⟨hr, hs, finiteProd hq hr, exists_mls _, hm, ?_⟩
  intro U V hu hv
  obtain ⟨e⟩ := hm U hu
  obtain ⟨f⟩ := hm V hv
  exact ⟨e.trans f.symm⟩

/-- An explicit countably infinite residually finite counterexample. -/
theorem counterexample :
    ∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧ Group.ResiduallyFinite G ∧
      LF G ∧ ¬ LS G ∧ (∃ U : Subgroup G, MLS U) ∧ IsoCondition G ∧ ¬ ConjCondition G := by
  let Q := alternatingGroup (Fin 5)
  have hq : LF Q := fun _ _ => inferInstance
  obtain ⟨_, _, hf, hex, _, hi⟩ := realization hq
  have : IsSimpleGroup Q := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨hc, hinf, hr⟩ := witness_size Q
  have hn : ¬ LS (Q × supportGroup Q) := by
    intro h
    exact a5_bad (solubleSurj h (MonoidHom.fst Q (supportGroup Q)) (fun x => ⟨(x,1),rfl⟩))
  exact ⟨Q × supportGroup Q, inferInstance, hc, hinf, hr, hf, hn, hex, hi,
    fun h => hn ((conj_iff_ls hf).mp h)⟩

/-- The universal direct-factor result, the negative instance of local
solubility, and the finite-quotient and residual restrictions for conjugacy. -/
theorem kourovka_4_19 :
    (∀ (Q : Type u) [Group Q], LF Q →
      ∃ (R : Type u) (_ : Group R), LF R ∧ LS R ∧ LF (Q × R) ∧
        (∃ U : Subgroup (Q × R), MLS U) ∧
        (∀ U : Subgroup (Q × R), MLS U → Nonempty (U ≃* R)) ∧
        IsoCondition (Q × R)) ∧
    (∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧ Group.ResiduallyFinite G ∧
      LF G ∧ ¬ LS G ∧ (∃ U : Subgroup G, MLS U) ∧ IsoCondition G ∧ ¬ ConjCondition G) ∧
    (∀ (G : Type u) [Group G] [Group.ResiduallyFinite G], LF G → (ConjCondition G ↔ LS G)) ∧
    (∀ (G F : Type u) [Group G] [Group F] [Finite F], LF G → ConjCondition G →
      ∀ f : G →* F, Function.Surjective f → Group.IsSolvable F) :=
  ⟨fun Q _ hq => ⟨↥(supportGroup Q), inferInstance, realization hq⟩,
   counterexample, fun _ _ _ => conj_iff_ls, fun _ _ _ _ _ _ h => finite_image_of_conj h⟩

end K419

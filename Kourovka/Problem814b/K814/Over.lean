import K814.Ambient
import K814.Rank
import K814.Closed

/-!
Place a countable closed group in the fixed permutation group. Transporting
the target of a self-embedding lets us realize it by an actual inclusion,
with the new level and the unchanged upper segment transported along with it.
-/

namespace K814

private theorem countable_target {G L : Type} [Group G] [Group L] [Countable G]
    (e : G ≃* L) : Countable L :=
  Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_le_of_injective e.symm.injective).trans
    Cardinal.mk_le_aleph0)

theorem initial_free {G : Type} [Group G] [Countable G] (hc : Closed G)
    (a b : G) (ha : a ≠ 1) (hab : R a b) (hba : ¬ R b a) :
    ∃ H : Subgroup P, Countable ↥H ∧ FreeOn H ∧ Closed ↥H ∧
      ∃ a b : H, a ≠ 1 ∧ R a b ∧ ¬ R b a := by
  obtain ⟨g, hg, hfree⟩ := initial (G := G)
  let e := MonoidHom.ofInjective (f := g) hg
  refine ⟨g.range, countable_target e, hfree, hc.transfer e, e a, e b, ?_,
    (R_map e a b).mpr hab, fun h => hba ((R_map e b a).mp h)⟩
  exact fun h => ha (e.injective (h.trans (map_one e).symm))

theorem extend_free {H : Subgroup P} [Countable ↥H] (hf : FreeOn H) (hc : Closed ↥H)
    (a b : H) (f : H →* H) (hi : Function.Injective f) (z : H)
    (ha : R (f a) z) (hn : ∀ x, ¬ (R (f x) z ∧ R z (f x)))
    (hb : ∀ t, R (f b) t → ∃ x, R t (f x) ∧ R (f x) t) :
    ∃ K : Subgroup P, H ≤ K ∧ Countable ↥K ∧ FreeOn K ∧ Closed ↥K ∧
      ∃ i : H →* K, (∀ x, (i x).val = x.val) ∧
        (∃ w : K, R (i a) w ∧ ∀ y : H, ¬ (R (i y) w ∧ R w (i y))) ∧
        ∀ t : K, R (i b) t → ∃ x : H, R t (i x) ∧ R (i x) t := by
  obtain ⟨g, hg, hfree, hfix⟩ := enlarge hf f hi
  let e := MonoidHom.ofInjective (f := g) hg
  have inc : H ≤ g.range := by
    intro x hx
    exact ⟨f ⟨x, hx⟩, hfix ⟨x, hx⟩⟩
  refine ⟨g.range, inc, countable_target e, hfree, hc.transfer e, e.toMonoidHom.comp f,
    fun x => hfix x, ⟨e z, (R_map e (f a) z).mpr ha, ?_⟩, ?_⟩
  · rintro y ⟨hyz, hzy⟩
    exact hn y ⟨(R_map e (f y) z).mp hyz, (R_map e z (f y)).mp hzy⟩
  · intro t
    obtain ⟨u, rfl⟩ := e.surjective t
    intro hu
    obtain ⟨x, hux, hxu⟩ := hb u ((R_map e (f b) u).mp hu)
    exact ⟨x, (R_map e u (f x)).mpr hux, (R_map e (f x) u).mpr hxu⟩

end K814

import K814.Input

/-! # Avoiding finitely many levels in a dense level order -/

namespace K814

variable {G : Type} [Group G]

/-- Move the lower endpoint strictly up the interval until the upper endpoint
and the new point have the same upper bounds among the listed elements. -/
private theorem dense_finite (l : Laws G)
    (dense : ∀ a b : G, R a b → ¬ R b a → ∃ z : G, R a z ∧ ¬ R z a ∧ R z b ∧ ¬ R b z)
    (A : Subgroup G) (S : Set A) (hS : S.Finite) (a b : G) (hab : R a b) (hba : ¬ R b a) :
    ∃ u : G, R a u ∧ ¬ R u a ∧ R u b ∧ ¬ R b u ∧
      ∀ x ∈ S, R u x.val → R b x.val := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨u, hau, hua, hub, hbu⟩ := dense a b hab hba
    exact ⟨u, hau, hua, hub, hbu, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨u, hau, hua, hub, hbu, hu⟩ := ih
    by_cases hx : R u x.val → R b x.val
    · refine ⟨u, hau, hua, hub, hbu, ?_⟩
      exact Set.forall_mem_insert.mpr ⟨hx, hu⟩
    push Not at hx
    have hxb := (l.total x.val b).resolve_right hx.2
    obtain ⟨v, hxv, hvx, hvb, hbv⟩ := dense x.val b hxb hx.2
    have huv := l.trans hx.1 hxv
    refine ⟨v, l.trans hau huv, fun hva => hua (l.trans huv hva), hvb, hbv, ?_⟩
    exact Set.forall_mem_insert.mpr
      ⟨fun h => (hvx h).elim, fun y hy hvy => hu y hy (l.trans huv hvy)⟩

/-- Density and finite level sets supply both interval choices in `Basic`. -/
theorem basic_of_levels (l : Laws G)
    (hom : ∀ p : Part G, (∀ x y : p.D, R (p.f x) (p.f y) ↔ R x.val y.val) →
      ∃ e : G ≃* G, ∀ x : p.D, e x.val = p.f x)
    (dense : ∀ a b : G, R a b → ¬ R b a → ∃ z : G, R a z ∧ ¬ R z a ∧ R z b ∧ ¬ R b z)
    (fin : ∀ A : Subgroup G, A.FG → ∃ S : Set A, S.Finite ∧
      ∀ x : A, ∃ y ∈ S, Same x.val y.val) : Basic G := by
  have choose : ∀ A : Subgroup G, A.FG → ∀ a b : G, R a b → ¬ R b a →
      ∃ u : G, R a u ∧ ¬ R u a ∧ R u b ∧ ¬ R b u ∧
        Miss A u ∧ ∀ x ∈ A, R u x → R b x := by
    intro A hA a b hab hba
    obtain ⟨S, hS, cov⟩ := fin A hA
    obtain ⟨u, hau, hua, hub, hbu, hu⟩ := dense_finite l dense A S hS a b hab hba
    have upper : ∀ x ∈ A, R u x → R b x := by
      intro x hx hux
      obtain ⟨y, hy, hxy, hyx⟩ := cov ⟨x, hx⟩
      exact l.trans (hu y hy (l.trans hux hxy)) hyx
    refine ⟨u, hau, hua, hub, hbu, ?_, upper⟩
    intro x hx
    exact hbu (l.trans (upper x.val x.property hx.2) hx.1)
  refine ⟨l, hom, ?_, ?_⟩
  · intro A hA a b hab hba
    obtain ⟨u, hau, hua, hub, hbu, hmiss, _⟩ := choose A hA a b hab hba
    exact ⟨u, hau, hua, hub, hbu, hmiss⟩
  · intro A B hA hB z hz
    have h1 : ¬ R z 1 := fun hz1 => hz 1 ⟨l.bot z, hz1⟩
    obtain ⟨u, _, _, huz, _, hmiss, upper⟩ :=
      choose (A ⊔ B) (hA.sup hB) 1 z (l.bot z) h1
    refine ⟨u, fun x => hmiss ⟨x.val, Subgroup.mem_sup_right x.property⟩,
      fun x => hmiss ⟨x.val, Subgroup.mem_sup_left x.property⟩, ?_⟩
    intro x
    have up := upper x.val (Subgroup.mem_sup_left x.property)
    refine ⟨⟨fun h => l.trans h huz, ?_⟩, ⟨up, fun h => l.trans huz h⟩⟩
    intro hxz
    exact (l.total x.val u).resolve_right (fun h => hz x ⟨hxz, up h⟩)

end K814

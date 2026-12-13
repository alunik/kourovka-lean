import K21122.Group
import K21122.Power

/-!
# A profinite group with countably infinitely many fourth powers

Coordinate n (starting at zero) receives the first n bits as its translation
and the next bit as its swap. This ties the finite factors together in a
closed subgroup. A nonidentity fourth power can occur at just one coordinate.
-/
set_option autoImplicit false

namespace K21122

instance (n : ℕ) : Finite (E n) :=
  Finite.of_injective (fun x : E n => (x.a, x.b, x.c, x.s, x.bit)) (by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact E.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

instance (n : ℕ) : TopologicalSpace (E n) := ⊥
instance (n : ℕ) : DiscreteTopology (E n) := ⟨rfl⟩

/-- Each translation vector is made of the preceding swap bits. -/
def linked : Subgroup (∀ n, E n) where
  carrier := {x | ∀ (j : ℕ) (i : Fin j), (x j).s i = (x i.val).bit}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy j i
    exact congrArg₂ (· + ·) (hx j i) (hy j i)
  inv_mem' := by
    intro x hx j i
    exact hx j i

theorem linked_closed : IsClosed (linked : Set (∀ n, E n)) := by
  change IsClosed {x : ∀ n, E n | ∀ (j : ℕ) (i : Fin j), (x j).s i = (x i.val).bit}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact (continuous_of_discreteTopology (f := fun x : E j => x.s i)).comp
      (continuous_apply j)
  · exact (continuous_of_discreteTopology (f := fun x : E i.val => x.bit)).comp
      (continuous_apply i.val)

instance : CompactSpace linked := isCompact_iff_compactSpace.mp linked_closed.isCompact

private theorem block_four {n : ℕ} (x : E n) :
    x ^ 4 = 1 ∨ (x.s = 0 ∧ x.bit = 1 ∧ x ^ 4 = centralE n) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  exact op_four x

private theorem at_four (x : linked) (n : ℕ) :
    (x ^ 4 : linked).val n = (x.val n) ^ 4 := by
  rw [Subgroup.coe_pow, Pi.pow_apply]

private theorem first_bit (x : linked) (n : ℕ) (hn : (x ^ 4 : linked).val n ≠ 1) :
    (x.val n).s = 0 ∧ (x.val n).bit = 1 ∧ (x ^ 4 : linked).val n = centralE n := by
  rw [at_four] at hn ⊢
  exact (block_four (x.val n)).resolve_left hn

private theorem later_trivial (x : linked) {i j : ℕ} (lt : i < j)
    (hi : (x ^ 4 : linked).val i ≠ 1) : (x ^ 4 : linked).val j = 1 := by
  by_contra hj
  have h := x.property j ⟨i, lt⟩
  change (x.val j).s ⟨i, lt⟩ = (x.val i).bit at h
  rw [(first_bit x j hj).1, (first_bit x i hi).2.1] at h
  exact zero_ne_one h

/-- A central value concentrated at a single coordinate. -/
def spike (n : ℕ) : linked :=
  ⟨fun j => if j = n then centralE j else 1, by
    intro j i
    change (if j = n then centralE j else (1 : E j)).s i =
      (if i.val = n then centralE i.val else (1 : E i.val)).bit
    split <;> split <;> rfl⟩

private theorem spike_self (n : ℕ) : (spike n).val n = centralE n := ite_eq_left rfl

private theorem spike_other {i n : ℕ} (h : i ≠ n) : (spike n).val i = 1 := ite_eq_right h

theorem spike_injective : Function.Injective spike := by
  intro n m e
  by_contra h
  have t := congrArg (fun z : linked => z.val n) e
  change (spike n).val n = (spike m).val n at t
  rw [spike_self, spike_other h] at t
  exact one_ne_zero (congrArg E.c t)

private theorem fourth_eq_spike (x : linked) (n : ℕ)
    (hn : (x ^ 4 : linked).val n ≠ 1) : x ^ 4 = spike n := by
  apply Subtype.ext
  funext j
  rcases lt_trichotomy j n with h | h | h
  · rw [spike_other h.ne]
    exact by_contra fun hj => hn (later_trivial x h hj)
  · subst j
    exact (first_bit x n hn).2.2.trans (spike_self n).symm
  · exact (later_trivial x h hn).trans (spike_other h.ne').symm

/-- Choose a single swap at n. Later translations must remember it. -/
def witness (n : ℕ) : linked :=
  ⟨fun j => ⟨fun u => if u = 0 then 1 else 0, 0, 0,
    fun i => if i.val = n then 1 else 0, if j = n then 1 else 0⟩,
    fun _ _ => rfl⟩

theorem witness_pow (n : ℕ) : witness n ^ 4 = spike n := by
  apply fourth_eq_spike
  rw [at_four]
  have e : (witness n).val n = hitE n := by
    apply E.ext
    · rfl
    · rfl
    · rfl
    · funext i
      exact ite_eq_right i.isLt.ne
    · exact ite_eq_left rfl
  rw [e, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  change op (op (hitE n) (hitE n)) (op (hitE n) (hitE n)) ≠ unitE n
  rw [op_hit]
  exact fun h => one_ne_zero (congrArg E.c h)

theorem fourth_range :
    (Set.range fun x : linked => x ^ (4 : ℕ)) = insert 1 (Set.range spike) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    by_cases h : ∀ n, (x ^ 4 : linked).val n = 1
    · exact Or.inl (Subtype.ext (funext h))
    · push Not at h
      obtain ⟨n, hn⟩ := h
      exact Or.inr ⟨n, (fourth_eq_spike x n hn).symm⟩
  · rintro y (rfl | ⟨n, rfl⟩)
    · exact ⟨1, one_pow _⟩
    · exact ⟨witness n, witness_pow n⟩

/-- A negative answer to P. Shumyatsky's question, Kourovka 21.122. -/
theorem kourovka_21_122 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
      (Set.range fun x : G => x ^ (4 : ℕ)).Infinite ∧
      (Set.range fun x : G => x ^ (4 : ℕ)).Countable := by
  refine ⟨linked, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  rw [fourth_range]
  exact ⟨(Set.infinite_range_of_injective spike_injective).mono (Set.subset_insert _ _),
    (Set.countable_range spike).insert 1⟩

end K21122

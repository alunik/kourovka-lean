import K937.ChainBase

namespace K937

/-- A finite subgroup of an arbitrary product of 2-groups is a 2-group.
Detect each element of prime order in a single coordinate. -/
theorem finite_subgroup_two (A : ℕ → Type) [∀ i, Group (A i)]
    (hp : ∀ i, IsPGroup 2 (A i)) (S : Subgroup (∀ i, A i)) [Finite S] : IsPGroup 2 S := by
  apply (isPGroup_iff_primeFactors_card_subset (by decide : 2 ≠ 0)).mpr
  intro p h
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp h
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hne : ∃ i, x.val i ≠ 1 := by
    by_contra! H
    exact (orderOf_eq_prime_iff.mp hx).2 (Subtype.ext (funext H))
  obtain ⟨i, hi⟩ := hne
  have hdiv : 2 ∣ p := by
    rw [← hx]
    exact ((hp i).dvd_orderOf hi).trans
      (orderOf_map_dvd ((Pi.evalMonoidHom A i).comp S.subtype) x)
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp hdiv
  exact Nat.mem_primeFactors.mpr ⟨hp', he ▸ dvd_refl p, by decide⟩

theorem finite_subgroup_solvable (A : ℕ → Type) [∀ i, Group (A i)]
    (hp : ∀ i, IsPGroup 2 (A i)) (S : Subgroup (∀ i, A i)) [Finite S] :
    Group.IsSolvable S := by
  have := (finite_subgroup_two A hp S).isNilpotent
  infer_instance

namespace Chain

variable {G : Type} [Group G] [Finite G]

/-- Raise a proper normal subgroup by a factor of two in the ambient group. -/
private lemma raise (hp : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (hne : N ≠ ⊤) :
    ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ N.relIndex M = 2 ∧ M.index < N.index := by
  let q := QuotientGroup.mk' N
  have hq := hp.to_quotient N
  have := hq.isNilpotent
  have hd : 2 ∣ Nat.card (G ⧸ N) :=
    hq.card_eq_or_dvd.resolve_left (fun h => hne (Subgroup.index_eq_one.mp h))
  obtain ⟨U, hu, hnorm⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  have hle : N ≤ U.comap q := hker.ge.trans (q.ker_le_comap U)
  have hr : N.relIndex (U.comap q) = 2 := by
    have e := Subgroup.relIndex_ker (U.comap q) q
    rw [hker, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N),
      hu] at e
    exact e
  refine ⟨U.comap q, inferInstance, hle, hr, ?_⟩
  have h := Subgroup.relIndex_mul_index hle
  rw [hr] at h
  have hn : 0 < N.index := Subgroup.index_pos
  omega

/-- A finite series of normal subgroups starting at the whole group,
extended by repetitions. Each additional constraint costs index at most two. -/
theorem series (hp : IsPGroup 2 G) (N : Subgroup G) [N.Normal] :
    ∃ D : ℕ → Subgroup G, D 0 = ⊤ ∧ (∀ j, (D j).Normal) ∧
      (∀ j, (D (j+1)).relIndex (D j) ≤ 2) ∧ ∃ m, D m = N := by
  induction he : N.index using Nat.strong_induction_on generalizing N with
  | h k ih =>
    by_cases ht : N = ⊤
    · exact ⟨fun _ => ⊤, rfl, fun _ => inferInstance, fun _ => by simp, 0, ht.symm⟩
    obtain ⟨M, hn, _, hrel, hlt⟩ := raise hp N ht
    obtain ⟨D, h0, hD, hd, m, hm⟩ := ih _ (hlt.trans_eq he) M rfl
    refine ⟨fun j => if j ≤ m then D j else N, by simp [h0], ?_, ?_, m+1, by simp⟩
    · intro j
      dsimp only
      split
      · exact hD j
      · infer_instance
    · intro j
      rcases lt_trichotomy j m with h | rfl | h
      · simpa only [ite_eq_left h.le, ite_eq_left (show j+1 ≤ m from h)] using hd j
      · simp [hm, hrel]
      · simp [h.not_ge, (show ¬ j+1 ≤ m by omega)]

end Chain
end K937

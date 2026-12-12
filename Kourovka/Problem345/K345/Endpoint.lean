import K345.Global

/-!
# A negative answer to Kourovka 3.45 (B. I. Plotkin)
The witness is a directed union of integral unitriangular groups. Its radical
for the hereditary class constructed in K345.Radical is the congruence
subgroup of level two. See the source note and written proof in the parent
directory, including the conventions on hereditary radicals.
-/

namespace K345

/-- In a torsion-free locally nilpotent group, a hereditary radical in
Plotkin's sense can contain a square without containing its square root. -/
theorem notebook_3_45 :
    ∃ (L : Type) (_ : Group L) (X : HereditaryRadical.{0}),
      (∀ (x : L) (k : ℕ), 0 < k → x^k = 1 → x = 1) ∧
      (∀ H : Subgroup L, H.FG → Group.IsNilpotent H) ∧
      ∃ x : L, x ∉ X.radical L ∧ x^2 ∈ X.radical L := by
  obtain ⟨X,hX⟩ := exists_radical_eq N N_normal (global_deep finite_deep) global_odd
  refine ⟨G, inferInstance, X, global_torsion,
    union_locally_nilpotent diagStep (fun i => ut_nilpotent (sz i)), ?_⟩
  rw [hX]
  exact nonisolated

end K345

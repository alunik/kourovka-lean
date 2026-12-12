import K1618.Stage
noncomputable section
namespace K1618.Stage
variable {Q A : Type} [Group Q] [AddCommGroup A] (S : Stage Q A)

theorem generates_of_span
    (h : AddSubgroup.closure (Set.range fun q : ↥(Subgroup.closure (Set.range S.letter)) =>
       S.act q.val S.seed) = ⊤) : S.Generates := by
  let H := Subgroup.closure (Set.range S.letter)
  have hu {x : Q} (hx : x ∈ H) : S.up x ∈ H := by
    suffices H ≤ H.comap S.up from this hx
    apply Subgroup.closure_le _ |>.mpr
    rintro _ ⟨i, rfl⟩
    change S.up (S.letter i) ∈ H
    rw [S.up_letter]
    exact Subgroup.subset_closure ⟨_, rfl⟩
  let L : AddSubgroup A :=
    { carrier := {a | S.base a ∈ H}
      add_mem' := by
        intro a b ha hb
        change S.base (a+b) ∈ H
        rw [S.base_add]
        exact H.mul_mem ha hb
      zero_mem' := by change S.base 0 ∈ H; simp
      neg_mem' := by
        intro a ha
        change S.base (-a) ∈ H
        rw [S.base_neg]
        exact H.inv_mem ha }
  have hbase (a : A) : S.base a ∈ H := by
    have hL : ⊤ ≤ L := by
      rw [← h]
      apply AddSubgroup.closure_le _ |>.mpr
      rintro _ ⟨q, rfl⟩
      change S.base (S.act q.val S.seed) ∈ H
      rw [← S.up_base_conj, ← S.letter_zero]
      exact H.mul_mem (H.mul_mem (hu q.property) (Subgroup.subset_closure ⟨_, rfl⟩))
        (H.inv_mem (hu q.property))
    exact hL (AddSubgroup.mem_top a)
  have aux (n : ℕ) (q : Q) (hq : ∀ i, n ≤ i → S.coord q i = 0) : q ∈ H := by
    induction n generalizing q with
    | zero =>
      have hq1 : q = 1 := by
        apply S.coord.injective
        rw [S.coord_one]
        ext i
        exact hq i (Nat.zero_le _)
      rw [hq1]; exact H.one_mem
    | succ n ih =>
      have hd : S.drop q ∈ H := ih (S.drop q) (by
        intro i hi
        rw [S.drop_apply]
        exact hq _ (Nat.succ_le_succ hi))
      exact S.split q ▸ H.mul_mem (hbase (S.hd q)) (hu hd)
  apply top_unique
  intro q _
  apply aux ((S.coord q).support.sup id + 1) q
  intro i hi
  by_contra hn
  have hle : i ≤ (S.coord q).support.sup id :=
    Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn)
  exact Nat.not_succ_le_self _ (hi.trans hle)
end K1618.Stage

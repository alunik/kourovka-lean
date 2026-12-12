import K1352.SumBinary

/-! The children of a unary term evaluated on a sum. We compare sums
on arbitrary sets by embedding both in their union, so that these
comparisons do not require choosing any ordering of the summands. -/

namespace K1352.Forest
variable {I X : Type} {T : I → Theory} (F : Forest T X) [AddCommGroup X]
variable (hadd : ∀ f : X → X, Endo F.m f → ∀ x y, f (x+y) = f x + f y)
include hadd

theorem sum_kid {u : F.Unary} {A : Finset ℕ} (ha : 1 < A.card)
    {y : X} (hy : y ∈ F.kids (F.real u (F.sv A))) :
    F.ground y ∨ (∃ a ∈ A, F.supported y {a}) ∨
    ∃ v : F.Unary, y = F.real v (F.sv A) ∧ F.ht (F.beta v.val) < F.ht (F.beta u.val) := by
  by_cases hg : F.ground y
  · exact Or.inl hg
  right
  obtain ⟨a,hd⟩ : ∃ a, ¬F.avoids a y := by
    by_contra h
    apply hg
    exact F.sum_support_of_avoids fun a _ => by
      by_contra h'
      exact h ⟨a,h'⟩
  have hA : a ∈ A := by
    by_contra hn
    exact hd (F.sum_avoids_of_supported
      (F.kid_support (F.sum_real_supported u (F.sum_sv_support hadd A)) hy) hn)
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne ha a
  let P : Finset ℕ := {a,b}
  have hp : a ∈ P := by simp [P]
  have hq : b ∈ P := by simp [P]
  have hs : P ⊆ A := by
    intro k hk
    rcases (show k = a ∨ k = b by simpa [P] using hk) with he | he
    · exact he ▸ hA
    · exact he ▸ hb
  let t := F.sv (A \ P)
  have hta : F.avoids a t := F.avoids_sdiff hadd hp A
  have htb : F.avoids b t := F.avoids_sdiff hadd hq A
  have hpair : F.sv P = F.v a + F.v b := Finset.sum_pair hba.symm
  have tr (v : F.Unary) :
      F.shear b t (F.real v (F.v a + F.v b)) = F.real v (F.sv A) := by
    rw [← hpair, F.sum_real_map (F.endo_shear _ _), F.shear_sv_sub hadd hq hs]
  have hx := F.sum_sv_dep hadd u hp
  rw [hpair] at hx
  have pull := (F.shear_transport hadd hba.symm htb hta _ hx).2
  rw [tr u] at pull
  obtain ⟨q,hchild,he⟩ := pull y hy hd
  by_cases hind : F.avoids b q
  · left
    refine ⟨a,hA,?_⟩
    rw [F.shear_fixed _ hind] at he
    rw [← he]
    have hsup := F.kid_support (F.sum_pair_support hadd u a b) hchild
    refine F.sum_support_mono (F.sum_support_inter hsup hind) ?_
    intro k hk
    exact Set.mem_singleton_iff.mpr ((show k = a ∨ k = b by simpa using hk.1).resolve_right hk.2)
  · right
    have hdep : ¬ F.avoids a q := by
      intro h'
      exact hd (he ▸ F.shear_avoids hadd b hta h')
    obtain ⟨v,hv⟩ := F.sum_binary_factor hadd hba.symm hchild hdep hind
    have ey : y = F.real v (F.sv A) := he.symm.trans (by rw [hv,tr v])
    refine ⟨v,ey,F.lower ?_⟩
    apply (F.sum_compare hadd u v A ha).2.mp
    rwa [← ey]

end K1352.Forest

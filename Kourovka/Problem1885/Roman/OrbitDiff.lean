import Roman.Defs

/-! Successive differences in a cyclic group. -/

open scoped IsMulCommutative
namespace Roman.Orbit

variable {G : Type*} [Group G]

/-- A forward invariant subgroup of a finitely generated abelian group is
also backward invariant when the automorphism preserves the ambient group. -/
private theorem reverse_mem (B D : Subgroup G) (f : MulAut G)
    (hab : IsMulCommutative B) (hfg : B.FG) (hDB : D ≤ B)
    (hfB : ∀ x ∈ B, f.symm x ∈ B) (hfD : ∀ x ∈ D, f x ∈ D) :
    ∀ x ∈ D, f.symm x ∈ D := by
  have : Group.FG B := (Group.fg_iff_subgroup_fg B).mpr hfg
  have : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let E (n : ℕ) : Submodule ℤ (Additive B) :=
    ((D.comap (f^n).toMonoidHom).subgroupOf B).toAddSubgroup.toIntSubmodule
  have hE : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n z hz
    change (f^(n+1)) z.toMul.val ∈ D
    rw [pow_succ', MulAut.mul_apply]
    exact hfD _ hz
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian ℤ (Additive B) from inferInstance) ⟨E, hE⟩
  have eq : E n = E (n+1) := hn _ (Nat.le_succ n)
  have lift (m : ℕ) (x : G) (hx : x ∈ B) : ∃ y ∈ B, (f^m) y = x := by
    induction m generalizing x with
    | zero => exact ⟨x, hx, by rw [pow_zero]; rfl⟩
    | succ m ih =>
      obtain ⟨y, hy, he⟩ := ih _ (hfB x hx)
      exact ⟨y, hy, by rw [pow_succ', MulAut.mul_apply, he, MulEquiv.apply_symm_apply]⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := lift n (f.symm x) (hfB x (hDB hx))
  have hmem : Additive.ofMul (⟨y, hy⟩ : B) ∈ E n := by
    rw [eq]
    change (f^(n+1)) y ∈ D
    rw [pow_succ', MulAut.mul_apply, he, MulEquiv.apply_symm_apply]
    exact hx
  rw [← he]
  exact hmem

private theorem cyclic_power (D : Subgroup G) (f : MulAut G) (hD : IsCyclic D)
    (hf : ∀ x ∈ D, f x ∈ D) (c : G) (hc : c ∈ D) :
    ∃ i : ℤ, f c = c^i := by
  obtain ⟨g, rfl⟩ := (D.isCyclic_iff_exists_zpowers_eq_top).mp hD
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hc
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hf g (Subgroup.mem_zpowers g))
  refine ⟨i, ?_⟩
  rw [← hj, map_zpow, ← hi, ← zpow_mul, ← zpow_mul, mul_comm i j]

private theorem cyclic_sign (B D : Subgroup G) (f : MulAut G)
    (hab : IsMulCommutative B) (hfg : B.FG) (hDB : D ≤ B) (hD : IsCyclic D)
    (hfB : ∀ x ∈ B, f.symm x ∈ B) (hfD : ∀ x ∈ D, f x ∈ D)
    (c : G) (hc : c ∈ D) (hinj : Function.Injective (fun i : ℤ => c^i)) :
    f c = c ∨ f c = c⁻¹ := by
  obtain ⟨r, hr⟩ := cyclic_power D f hD hfD c hc
  obtain ⟨s, hs⟩ := cyclic_power D f.symm hD (reverse_mem B D f hab hfg hDB hfB hfD) c hc
  have hm : r*s = 1 := by
    apply hinj
    change c^(r*s) = c^(1:ℤ)
    rw [zpow_mul, ← hr, ← map_zpow, ← hs, MulEquiv.apply_symm_apply, zpow_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with h | h
  · left; simpa [h] using hr
  · right; simpa [h] using hr

theorem diff_fixed (B : Subgroup G) (f : MulAut G)
    (hab : IsMulCommutative B) (hfg : B.FG) (hfB : ∀ x ∈ B, f.symm x ∈ B)
    (y : ℕ → G) (hy : Function.Injective y) (hyB : ∀ i, y i ∈ B)
    (hfy : ∀ i, f (y i) = y (i+1))
    (x d : G) (hd : Function.Injective (fun n : ℕ => d^n))
    (hline : ∀ n, ∃ m : ℕ, y n = x * d^m) :
    ∃ c ∈ B, Function.Injective (fun n : ℕ => c^n) ∧ f (y 0) = y 0*c ∧ f c = c := by
  let e (i : ℕ) := (y i)⁻¹ * y (i+1)
  let D := Subgroup.closure (Set.range e)
  have heD (i : ℕ) : e i ∈ D := Subgroup.subset_closure ⟨i, rfl⟩
  have hDB : D ≤ B := by
    apply (Subgroup.closure_le B).mpr
    rintro _ ⟨i, rfl⟩
    exact B.mul_mem (B.inv_mem (hyB _)) (hyB _)
  have hDd : D ≤ Subgroup.zpowers d := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hline i
    obtain ⟨k, hk⟩ := hline (i+1)
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨-(j:ℤ) + k, ?_⟩
    change d^(-(j:ℤ) + k) = (y i)⁻¹ * y (i+1)
    rw [hj, hk, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
    group
  have he (i : ℕ) : f (e i) = e (i+1) := by simp only [e, map_mul, map_inv, hfy]
  have hfD : ∀ z ∈ D, f z ∈ D := by
    have hle : D ≤ D.comap f.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change f (e i) ∈ D
      rw [he]
      exact heD _
    exact fun _ hz => hle hz
  have hi : Function.Injective (fun i : ℤ => (e 0)^i) := by
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hDd (heD 0))
    have hr0 : r ≠ 0 := by
      intro hr0
      have h01 : y 0 = y 1 := inv_mul_eq_one.mp (by simpa [hr0] using hr.symm)
      exact Nat.zero_ne_one (hy h01)
    have hd' := injective_zpow_iff_not_isOfFinOrder.mpr
      (injective_pow_iff_not_isOfFinOrder.mp hd)
    intro i j hij
    apply mul_left_cancel₀ hr0
    apply hd'
    change d^(r*i) = d^(r*j)
    rw [zpow_mul, zpow_mul, hr]
    exact hij
  refine ⟨e 0, hDB (heD 0), ?_, ?_, ?_⟩
  · exact injective_pow_iff_not_isOfFinOrder.mpr (injective_zpow_iff_not_isOfFinOrder.mp hi)
  · simp only [hfy, e, mul_inv_cancel_left]
  · rcases cyclic_sign B D f hab hfg hDB (Subgroup.isCyclic_of_le hDd)
      hfB hfD (e 0) (heD 0) hi with h | h
    · exact h
    · rw [he] at h
      have h02 : y 2 = y 0 := by
        change (y 1)⁻¹ * y 2 = ((y 0)⁻¹ * y 1)⁻¹ at h
        rw [mul_inv_rev, inv_inv] at h
        exact mul_left_cancel h
      have := hy h02
      omega

end Roman.Orbit

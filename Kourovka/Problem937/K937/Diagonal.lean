import K937.Limit
namespace K937.Ultra
open Filter
noncomputable section
variable (D : ℕ → DV)
/-- Countable completeness of the valued field obtained from the free ultrafilter. -/
theorem diagonal (x : ℕ → (limit D).K)
    (hx : ∀ i j : ℕ, i ≤ j → (limit D).Ge (x j - x i) i) :
    ∃ y, ∀ i : ℕ, (limit D).Ge (y - x i) i := by
  classical
  choose z hz using fun j => (Ideal.Quotient.mk_surjective (I:=small D) (x j))
  have e (j) : mk D (z j) = x j := hz j
  have h (i j : ℕ) (hij : i ≤ j) :
      ∀ᶠ n in U, (D n).Ge ((z j).val n - (z i).val n) i := by
    have hh := hx i j hij
    rw [← e j, ← e i] at hh
    change (limit D).Ge (mk D (z j) - mk D (z i)) i at hh
    rw [← map_sub] at hh
    exact (limit_ge D (z j - z i) i).mp hh
  let good (n j : ℕ) := ∀ i ≤ j, (D n).Ge ((z j).val n - (z i).val n) i
  have good0 (n) : good n 0 := by
    intro i hi
    have : i = 0 := by omega
    subst i
    rw [sub_self]
    exact (D n).ge_zero _
  have hg (j) : ∀ᶠ n in U, good n j := by
    exact (eventually_all_finite (Set.finite_Iic j)).mpr (fun i hi => h i j hi)
  let k (n : ℕ) := Nat.findGreatest (good n) n
  have hk (n) : good n (k n) := Nat.findGreatest_spec (Nat.zero_le _) (good0 n)
  let y (n : ℕ) := (z (k n)).val n
  have hy (i : ℕ) : ∀ᶠ n in U, (D n).Ge (y n - (z i).val n) i := by
    filter_upwards [large (i:=i), hg i] with n hn hj
    exact hk n i (Nat.le_findGreatest hn hj)
  have mem : y ∈ bd D := by
    obtain ⟨j,hj⟩ := (z 0).property
    refine ⟨min 0 j, ?_⟩
    filter_upwards [hy 0,hj] with n hn hl
    have hr := (D n).ge_add ((D n).ge_mono hn (show min 0 j ≤ (↑(0:ℕ):ℤ) by simp))
      ((D n).ge_mono hl (min_le_right _ _))
    rwa [sub_add_cancel] at hr
  refine ⟨mk D ⟨y,mem⟩, fun i => ?_⟩
  rw [← e i]
  change (limit D).Ge (mk D _ - mk D _) i
  rw [← map_sub]
  exact (limit_ge D _ _).mpr (hy i)
end
end K937.Ultra

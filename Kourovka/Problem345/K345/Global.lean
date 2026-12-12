import K345.Bridge
import K345.Odd
import K345.Squares
import K345.Nil

namespace K345
open Subgroup
noncomputable section

theorem global_nonsquare (i : ℕ) (x : Stage i) (hx : LeadingOdd x.val) :
    ¬ ∃ y : G, y^2 = put i x := by
  rintro ⟨y,he⟩
  obtain ⟨j,b,rfl⟩ := repr_exists diagStep y
  let k := max i j
  have hi : i ≤ k := le_max_left _ _
  have hj : j ≤ k := le_max_right _ _
  have heq : (liftTo j k hj b)^2 = liftTo i k hi x := by
    apply incl_inj diagStep diagStep_inj k
    rw [map_pow,incl_ascend,incl_ascend]
    exact he
  have ho := advance hi (x := x) (fun _ z => LeadingOdd z) (fun _ => twice_leading) hx
  apply leading_not_sq ho (ut_upper (liftTo j k hj b).property)
  exact congrArg Subtype.val heq

theorem global_odd (d : ℕ) (P : Subgroup G) (hc : Chain d P ⊤) (hp : ¬ P ≤ N)
    (r : ℕ) : ∃ x ∈ P.lowerCentralSeries r, x ∉ N ∧ ¬ ∃ y : G, y^2=x := by
  obtain ⟨x,hx,ho⟩ := Set.not_subset.mp (show ¬ (P : Set G) ⊆ N from hp)
  obtain ⟨i,a,rfl⟩ := repr_exists diagStep x
  have hpack := packed_start (ut_upper a.property) (mt (mem_N a).mpr ho)
  obtain ⟨M,hM⟩ := finite_odd d r (sz i + sz i) (by have := sz_gt i; omega)
  let k := max i M
  have hi : i ≤ k := le_max_left _ _
  have hb := advance hi (x := a) (fun _ z => Packed z (sz i))
    (fun _ h => h.double) hpack
  have ht := chain_atStage hc k
  rw [top_atStage] at ht
  have ht' : (liftTo i k hi a).val ∈ atStage P k :=
    (atStage_mem _).mpr (by rw [show put k (liftTo i k hi a) = put i a from incl_ascend diagStep hi a]; exact hx)
  obtain ⟨z,hz,hodd⟩ := hM _ _ _ ((le_max_right i M).trans (sz_gt k).le) ht ht' hb.spread
  obtain ⟨b,he,hb'⟩ := in_global_term P k r hz
  have hlead : LeadingOdd b.val := he.symm ▸ hodd
  exact ⟨put k b,hb',mt (mem_N b).mp (leading_not_even hlead),global_nonsquare k b hlead⟩

theorem global_torsion (x : G) (k : ℕ) (hk : 0 < k) (h : x^k=1) : x=1 := by
  obtain ⟨i,a,rfl⟩ := repr_exists diagStep x
  have hp : a^k=1 := incl_inj diagStep diagStep_inj i (by rw [map_pow,map_one]; exact h)
  have ha : a.val=1 := ut_torsionFree (ut_upper a.property) hk (congrArg Subtype.val hp)
  rw [show a = 1 from Subtype.ext ha, map_one]

theorem nonisolated : ∃ x : G, x ∉ N ∧ x^2 ∈ N := by
  let i : Fin (sz 0) := ⟨0,by simp [sz]⟩
  let j : Fin (sz 0) := ⟨1,by simp [sz]⟩
  have hij : i < j := by decide
  obtain ⟨a,ha,he⟩ := ut_T hij 1
  let b : Stage 0 := ⟨a,ha⟩
  refine ⟨put 0 b,?_,?_⟩
  · intro hb
    have h := (mem_N b).mp hb i j
    change (2:ℤ) ∣ (a.val - 1) i j at h
    rw [he, add_sub_cancel_left, Matrix.single_apply_same] at h
    norm_num at h
  · rw [← map_pow, mem_N]
    have hs : Matrix.single i j (1:ℤ) * Matrix.single i j (1:ℤ) = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ hij.ne' _
    obtain ⟨c,hc,hec⟩ := ev_T hij 2 (dvd_refl _)
    have h : a^2 = c := by
      apply Units.ext
      rw [pow_two,Units.val_mul,he,hec,add_mul,one_mul,mul_add,mul_one,hs,
        add_zero,add_assoc,← Matrix.single_add]
      norm_num
    change EvenM (a^2)
    rw [h]
    exact ev_even hc
end
end K345

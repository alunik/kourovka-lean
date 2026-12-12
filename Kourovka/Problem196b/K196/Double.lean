import K196.Basic
import K196.DihBase
import Mathlib.Tactic.Group

namespace K196
open Subgroup DihedralGroup
namespace Double
variable {G Q : Type*} [Group G] [Group Q] {A : Bool → Subgroup G}

private lemma mem_prod {Z U : Subgroup Q} (hi : Z.relIndex U = 2)
    {a b : Q} (ha : a ∈ U) (hb : b ∈ U) :
    a*b ∈ Z ↔ (a ∈ Z ↔ b ∈ Z) :=
  Subgroup.mul_mem_iff_of_index_two (H := Z.subgroupOf U) hi
    (a := (⟨a,ha⟩ : U)) (b := (⟨b,hb⟩ : U))

private noncomputable def reflect (i : Bool) : DihedralGroup 0 := sr (if i then 0 else 1)

open scoped Classical in
private noncomputable def signMap (π : G →* Q) (Z : Subgroup Q)
    (i : Bool) (hi : Z.relIndex ((A i).map π) = 2) : A i →* DihedralGroup 0 where
  toFun x := if π x.val ∈ Z then 1 else reflect i
  map_one' := by simp
  map_mul' := by
    intro x y
    have h := mem_prod hi (Subgroup.mem_map_of_mem π x.property) (Subgroup.mem_map_of_mem π y.property)
    simp only [Subgroup.coe_mul, map_mul, h]
    by_cases hx : π x.val ∈ Z <;> by_cases hy : π y.val ∈ Z <;>
      simp [hx, hy, reflect]

private lemma onto {f : G →* DihedralGroup 0}
    (h : ∀ i, ∃ x, f x = reflect i) : Function.Surjective f := by
  obtain ⟨x, hx⟩ := h true
  obtain ⟨y, hy⟩ := h false
  change f x = sr 0 at hx
  change f y = sr 1 at hy
  have huv : f (x*y) = r 1 := by rw [map_mul, hx, hy, sr_mul_sr, sub_zero]
  have rot (j : ZMod 0) : f ((x*y) ^ (show ℤ from j)) = r j := by
    rw [map_zpow, huv, r_one_zpow]
    change r (n := 0) (show ℤ from (↑(show ℤ from j) : ℤ)) = r j
    simp
  rintro (j|j)
  · exact ⟨_, rot j⟩
  · exact ⟨x * ((x*y) ^ (show ℤ from j)), by rw [map_mul, hx, rot, sr_mul_r, zero_add]⟩

private def evalD (a b : Q) : DihedralGroup 0 → Q
  | r j => (a*b) ^ (show ℤ from j)
  | sr j => a * (a*b) ^ (show ℤ from j)

private lemma eval_step (a b : Q) (ha : a * a = 1) (hb : b * b = 1)
    (i : Bool) (d : DihedralGroup 0) :
    evalD a b (reflect i * d) = (if i then a else b) * evalD a b d := by
  cases i
  · cases d with
    | r j =>
      change a * (a*b) ^ ((1:ℤ) + (show ℤ from j)) = b * (a*b) ^ (show ℤ from j)
      rw [zpow_add, zpow_one, ← mul_assoc, ← mul_assoc, ha, one_mul]
    | sr j =>
      have hi : (a*b)⁻¹ = b*a := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right ha]
      change (a*b) ^ ((show ℤ from j) - 1) = b * (a * (a*b) ^ (show ℤ from j))
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, hi, mul_assoc]
  · cases d <;> simp [reflect, evalD, ← mul_assoc, ha]

private lemma edge_in (A : Bool → Subgroup G) (i : Bool) : edge A ≤ A i := by
  cases i
  · exact inf_le_right
  · exact inf_le_left

private lemma glue (hA : ProperAmalgam A) (π : G →* Q) (Z : Subgroup Q)
    (hZ : (edge A).map π = Z)
    (hi : ∀ i, Z.relIndex ((A i).map π) = 2) :
    ∃ f : G →* DihedralGroup 0, Function.Surjective f ∧
      (∀ i, ∀ x ∈ A i, π x ∈ Z → f x = 1) ∧
      (∀ i, ∀ x ∈ A i, π x ∉ Z → f x = reflect i) := by
  classical
  let F : ∀ i, A i →* DihedralGroup 0 := fun i => signMap π Z i (hi i)
  have hc : Pushout.Compatible F := by
    intro i x hx hy
    have he : x ∈ edge A := by cases i <;> first | exact ⟨hx, hy⟩ | exact ⟨hy, hx⟩
    have hh : π x ∈ Z := hZ ▸ Subgroup.mem_map_of_mem π he
    simp [F, signMap, hh]
  obtain ⟨f, hf⟩ := Pushout.extend hA hc
  have he (i : Bool) (x : G) (hx : x ∈ A i) :
        f x = if π x ∈ Z then 1 else reflect i :=
    DFunLike.congr_fun (hf i) (⟨x,hx⟩ : A i)
  refine ⟨f, onto ?_, fun i x hx h => (he i x hx).trans (ite_eq_left h),
                         fun i x hx h => (he i x hx).trans (ite_eq_right h)⟩
  intro i
  obtain ⟨q, ⟨x, hx, rfl⟩, hn, _⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp (hi i)
  exact ⟨x, (he i x hx).trans (ite_eq_right hn)⟩

theorem both_two (hA : ProperAmalgam A) (π : G →* Q) (hπ : Function.Surjective π)
    (hi : ∀ i, ((edge A).map π).relIndex ((A i).map π) = 2) :
    (lower G).map π ≤ (edge A).map π := by
  let Z := (edge A).map π
  let U := fun i => (A i).map π
  have hz (i) : Z ≤ U i := Subgroup.map_mono (edge_in A i)
  have hn (i) : U i ≤ Subgroup.normalizer (Z : Set Q) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (hz i)).mp
      (Subgroup.normal_of_index_eq_two (hi i))
  have hgen : U true ⊔ U false = ⊤ := by
    dsimp [U]
    rw [← Subgroup.map_sup, hA.generate, Subgroup.map_top, π.range_eq_top_of_surjective hπ]
  have : Z.Normal := Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hgen ▸ (sup_le (hn true) (hn false))))
  let q := QuotientGroup.mk' Z
  obtain ⟨f, hf, f0, f1⟩ := glue hA π Z rfl hi
  have gen (i : Bool) : ∃ a ∈ U i, a ∉ Z :=
    let ⟨a, ha, ha', _⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp (hi i)
    ⟨a, ha, ha'⟩
  choose u hu hu' using gen
  let v := fun i => q (u i)
  have hs (i) : v i * v i = 1 := by
    change q _ * q _ = _
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr ((mem_prod (hi i) (hu i) (hu i)).mpr Iff.rfl)
  let e := evalD (v true) (v false)
  have he : e 1 = 1 := by change (v true * v false) ^ (0:ℤ) = 1; rw [zpow_zero]
  have step (i : Bool) {x : G} (hx : x ∈ A i) (y : G)
      (hy : e (f y) = q (π y)) : e (f (x * y)) = q (π (x * y)) := by
    rw [map_mul, map_mul, map_mul]
    by_cases h : π x ∈ Z
    · have hh : q (π x) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      rw [f0 i x hx h, one_mul, hh, one_mul, hy]
    have hv : q (π x) = v i := by
      rw [← inv_mul_eq_one, show v i = q (u i) from rfl, ← map_inv, ← map_mul]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact (mem_prod (hi i) ((U i).inv_mem (Subgroup.mem_map_of_mem π hx)) (hu i)).mpr
        (iff_of_false (fun hh => h (Z.inv_mem_iff.mp hh)) (hu' i))
    rw [f1 i x hx h, hv, ← hy]
    change evalD (v true) (v false) _ = v i * _
    rw [eval_step _ _ (hs true) (hs false)]
    cases i <;> rfl
  have all (x : G) : e (f x) = q (π x) := by
    have hx : x ∈ A true ⊔ A false := hA.generate.symm ▸ (Subgroup.mem_top x)
    rw [Subgroup.sup_eq_closure] at hx
    induction hx using Subgroup.closure_induction_left with
    | one => rw [map_one, map_one, map_one, he]
    | mul_left a ha _ _ ih =>
      rcases ha with h|h
      · exact step true h _ ih
      · exact step false h _ ih
    | inv_mul_cancel a ha _ _ ih =>
      rcases ha with h|h
      · exact step true ((A true).inv_mem h) _ ih
      · exact step false ((A false).inv_mem h) _ ih
  rintro _ ⟨x,hx,rfl⟩
  have hfx := lower_map_mem f hf hx
  rw [dih_lower, Subgroup.mem_bot] at hfx
  exact (QuotientGroup.eq_one_iff _).mp ((all x).symm.trans (by rw [hfx, he]))

end Double
end K196

import K196.Density
import K196.Infinite
import Mathlib.Tactic.Group

namespace K196
open Subgroup
variable {G : Type*} [Group G] {A : Bool → Subgroup G}

theorem edge_le_side (A : Bool → Subgroup G) (i : Bool) : edge A ≤ A i := by
  cases i
  · exact inf_le_right
  · exact inf_le_left

private lemma side_prod (hA : ProperAmalgam A) (i : Bool) (K : Subgroup G) [K.Normal]
    (hd : A i ≤ K ⊔ edge A) (g : G) :
    ∃ k ∈ K, ∃ t ∈ A (!i), k * t = g := by
  apply mem_sup_of_normal_left.mp
  have ha : A i ≤ K ⊔ A (!i) := hd.trans (sup_le_sup_left (edge_le_side A (!i)) _)
  have htop : A i ⊔ A (!i) = ⊤ := by
    cases i
    · exact (sup_comm _ _).trans hA.generate
    · exact hA.generate
  apply (sup_le ha (le_sup_right : A (!i) ≤ K ⊔ A (!i)) : A i ⊔ A (!i) ≤ K ⊔ A (!i))
  rw [htop]
  exact mem_top _

private lemma a_split (i : Bool) (K : Subgroup G) [K.Normal]
    (hd : A i ≤ K ⊔ edge A) {a : G} (ha : a ∈ A i) :
    ∃ k ∈ A i, k ∈ K ∧ ∃ h ∈ edge A, k * h = a := by
  obtain ⟨k, hk, h, hh, e⟩ := mem_sup_of_normal_left.mp (hd ha)
  refine ⟨k, ?_, hk, h, hh, e⟩
  exact ((A i).mul_mem_cancel_right (edge_le_side A i hh)).mp (e.symm ▸ ha)

private lemma exists_marks (hA : ProperAmalgam A) (i : Bool) (x : G) :
    ∃ s : List G, ∀ (K : Subgroup G) [K.Normal], A i ≤ K ⊔ edge A →
      ∀ (r : G), (∀ p ∈ s, r⁻¹ * p ∉ K ⊔ edge A) →
      ∃ m ∈ leafGroup A i K (K ⊔ edge A) r, ∃ t ∈ A (!i), m * t = x := by
  let P := fun x : G => ∃ s : List G, ∀ (K : Subgroup G) [K.Normal], A i ≤ K ⊔ edge A →
      ∀ (r : G), (∀ p ∈ s, r⁻¹ * p ∉ K ⊔ edge A) →
      ∃ m ∈ leafGroup A i K (K ⊔ edge A) r, ∃ t ∈ A (!i), m * t = x
  have step : ∀ {x y : G}, P x → (y ∈ A i ∨ y ∈ A (!i)) → P (x * y) := by
    rintro x y ⟨s, hs⟩ h
    refine ⟨x :: s, fun K _ hd r hr => ?_⟩
    let M := leafGroup A i K (K ⊔ edge A) r
    obtain ⟨m, hm, t, ht, he⟩ := hs K hd r (fun p hp => hr p (List.mem_cons_of_mem _ hp))
    rcases h with ha | hb
    · obtain ⟨k, hki, hk, h, hh, ey⟩ := a_split i K hd ha
      have hMK : M ≤ K := by
        apply (Subgroup.closure_le K).mpr
        rintro z (⟨_, hz⟩ | ⟨u, _, _, a, _, haz, rfl⟩)
        · exact hz
        · exact (inferInstance : K.Normal).conj_mem _ haz u
      have hnt : r⁻¹ * t ∉ K ⊔ edge A := by
        intro hrt
        apply hr x List.mem_cons_self
        rw [← he, ← mul_assoc]
        have hkm : r⁻¹ * m * r ∈ K := Subgroup.Normal.conj_mem' (inferInstance : K.Normal) m (hMK hm) r
        simpa [mul_assoc] using (K ⊔ edge A).mul_mem (Subgroup.mem_sup_left hkm) hrt
      have hmt : t * k * t⁻¹ ∈ M :=
        Subgroup.subset_closure (Or.inr ⟨t, ht, hnt, k, hki, hk, rfl⟩)
      refine ⟨_, M.mul_mem hm hmt, _, (A (!i)).mul_mem ht (edge_le_side A (!i) hh), ?_⟩
      rw [← he, ← ey]
      group
    · exact ⟨m, hm, t*y, (A (!i)).mul_mem ht hb, by rw [← he, mul_assoc]⟩
  have hx : x ∈ A i ⊔ A (!i) := by
    have htop : A i ⊔ A (!i) = ⊤ := by
      cases i
      · exact (sup_comm _ _).trans hA.generate
      · exact hA.generate
    rw [htop]
    exact mem_top _
  rw [Subgroup.sup_eq_closure] at hx
  change P x
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨[], fun K _ _ r _ => ⟨1, one_mem _, 1, one_mem _, one_mul _⟩⟩
  | mul_right _ _ _ hy ih => exact step ih hy
  | mul_inv_cancel _ _ _ hy ih =>
    rcases hy with h | h
    · exact step ih (Or.inl ((A i).inv_mem h))
    · exact step ih (Or.inr ((A (!i)).inv_mem h))

private lemma generate_kernel (hA : ProperAmalgam A) (i : Bool)
    (K : Subgroup G) [K.Normal] (hd : A i ≤ K ⊔ edge A)
    (S : Subgroup G) (hB : ∀ t ∈ A (!i), t ∈ K → t ∈ S)
    (hleaf : ∀ t ∈ A (!i), ∀ a ∈ A i, a ∈ K → t * a * t⁻¹ ∈ S) : K ≤ S := by
  let T := S ⊓ K
  let P := fun x : G => ∃ m ∈ T, ∃ t ∈ A (!i), m * t = x
  have step : ∀ {x y : G}, P x → (y ∈ A i ∨ y ∈ A (!i)) → P (x * y) := by
    rintro x y ⟨m,hm,t,ht,rfl⟩ (ha|hb)
    · obtain ⟨k, hki, hk, h, hh, rfl⟩ := a_split i K hd ha
      have hmt : t * k * t⁻¹ ∈ T :=
        ⟨hleaf t ht k hki hk, (inferInstance : K.Normal).conj_mem _ hk t⟩
      exact ⟨_, T.mul_mem hm hmt, _, (A (!i)).mul_mem ht (edge_le_side A (!i) hh), by group⟩
    · exact ⟨m, hm, t*y, (A (!i)).mul_mem ht hb, (mul_assoc ..).symm⟩
  have all (x : G) : P x := by
    have hx : x ∈ A i ⊔ A (!i) := by
      have htop : A i ⊔ A (!i) = ⊤ := by
        cases i
        · exact (sup_comm _ _).trans hA.generate
        · exact hA.generate
      rw [htop]
      exact mem_top _
    rw [Subgroup.sup_eq_closure] at hx
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨1, one_mem _, 1, one_mem _, one_mul _⟩
    | mul_right _ _ _ hy ih => exact step ih hy
    | mul_inv_cancel _ _ _ hy ih =>
      rcases hy with h | h
      · exact step ih (Or.inl ((A i).inv_mem h))
      · exact step ih (Or.inr ((A (!i)).inv_mem h))
  intro x hx
  obtain ⟨m, hm, t, ht, rfl⟩ := all x
  exact S.mul_mem hm.1 (hB t ht ((K.mul_mem_cancel_left hm.2).mp hx))

private theorem leaf_le_kernel {i : Bool} {K R : Subgroup G} [K.Normal] {r : G} :
    leafGroup A i K R r ≤ K := by
  apply (Subgroup.closure_le K).mpr
  rintro z (⟨_, hz⟩ | ⟨t, _, _, a, _, ha, rfl⟩)
  · exact hz
  · exact (inferInstance : K.Normal).conj_mem _ ha t

private lemma moved_color {K R : Subgroup G} [K.Normal] (hK : K ≤ R)
    {p r x t : G} (hr : r⁻¹ * p ∈ R) (hx : x * t⁻¹ ∈ K)
    (hm : p⁻¹ * x * p ∉ R) : r⁻¹ * (t⁻¹ * r) ∉ R := by
  intro hh
  have h1 : r⁻¹ * (x * t⁻¹) * r ∈ R :=
    hK (Subgroup.Normal.conj_mem' (inferInstance : K.Normal) _ hx r)
  have h2 := R.mul_mem h1 (R.inv_mem hh)
  apply hm
  convert R.mul_mem (R.mul_mem (R.inv_mem hr) h2) hr using 1
  group

theorem star_power (hA : ProperAmalgam A) (i : Bool)
    (hd : A i ≤ profClose (edge A)) {x : G} (hx : x ∈ lower G) :
    ∃ n : ℕ, 0 < n ∧ x ^ n ∈ profClose (edge A) := by
  by_contra h
  have hpow : ∀ n : ℕ, 0 < n → x ^ n ∉ profClose (edge A) := fun n hn hm => h ⟨n, hn, hm⟩
  obtain ⟨s, hs⟩ := exists_marks hA i x
  obtain ⟨n, hn⟩ := fresh_power _ hpow s
  let p := x ^ n
  have hsep : ∀ y ∈ x :: s.map (fun a => p⁻¹ * a), y ∉ profClose (edge A) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simpa using hpow 1 Nat.one_pos
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact hn a ha
  obtain ⟨L, hL⟩ := separate_list (edge A) _ hsep
  let K := L.toSubgroup
  let R := K ⊔ edge A
  have hK : K ≤ R := le_sup_left
  have hi : A i ≤ R := hd.trans (prof_le _ L)
  have hm : p⁻¹ * x * p ∉ R := by
    rw [mul_assoc, show x * p = p * x from (Commute.self_pow x n).eq, inv_mul_cancel_left]
    exact hL x List.mem_cons_self
  obtain ⟨k,hk,r,hr,hkr⟩ := side_prod hA i K hi p
  have hrp : r⁻¹ * p ∈ R := by
    rw [← hkr, ← mul_assoc]
    exact hK (Subgroup.Normal.conj_mem' (inferInstance : K.Normal) k hk r)
  have hav : ∀ a ∈ s, r⁻¹ * a ∉ R := by
    intro a ha he
    apply hL _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    change p⁻¹ * a ∈ R
    simpa [mul_assoc] using R.mul_mem (R.inv_mem hrp) he
  let M := leafGroup A i K R r
  obtain ⟨m, hmM, t, ht, hmt⟩ := hs K hi r hav
  have hxt : x * t⁻¹ ∈ K := by
    rw [← hmt, mul_inv_cancel_right]
    exact leaf_le_kernel hmM
  have hmove := moved_color hK hrp hxt hm
  have ha : ∃ a ∈ A i, a ∈ K ∧ a ∉ A (!i) := by
    obtain ⟨a, hai, hna⟩ := hA.proper i
    obtain ⟨u, hui, hu, v, hv, huv⟩ := a_split i K hi hai
    exact ⟨u, hui, hu, fun hf => hna (huv ▸ (A (!i)).mul_mem hf (edge_le_side A (!i) hv))⟩
  have hinf : ¬ M.FiniteIndex :=
    leaf_infinite hA i K R hK hi hr ((A (!i)).mul_mem ((A (!i)).inv_mem ht) hr) hmove ha
  let S := M ⊔ zpowers x
  have htS : t ∈ S := by
    have hxS : x ∈ S := Subgroup.mem_sup_right (mem_zpowers x)
    rw [← hmt] at hxS
    exact (S.mul_mem_cancel_left (Subgroup.mem_sup_left hmM)).mp hxS
  have hret (z : G) (hz : z ∈ A (!i)) (hnz : r⁻¹ * z ∉ R)
      (a : G) (hai : a ∈ A i) (hak : a ∈ K) : z * a * z⁻¹ ∈ S := by
    apply Subgroup.mem_sup_left
    exact Subgroup.subset_closure (Or.inr ⟨z, hz, hnz, a, hai, hak, rfl⟩)
  apply hinf
  apply (mem_lower.mp hx) M
  apply finiteIndex_of_le (H := K)
  refine generate_kernel hA i K hi S ?_ ?_
  · intro z hz hkz
    exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl ⟨hz,hkz⟩))
  · intro z hz a hai hak
    by_cases hnz : r⁻¹ * z ∈ R
    · have hf : r⁻¹ * (t⁻¹ * z) ∉ R := by
        intro h'
        apply hmove
        simpa [mul_assoc] using R.mul_mem h' (R.inv_mem hnz)
      have h' := hret _ ((A (!i)).mul_mem ((A (!i)).inv_mem ht) hz) hf a hai hak
      convert S.mul_mem (S.mul_mem htS h') (S.inv_mem htS) using 1
      group
    · exact hret z hz hnz a hai hak
end K196

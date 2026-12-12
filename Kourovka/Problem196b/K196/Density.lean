import K196.Basic
import Mathlib.Data.Set.Finite.Basic

namespace K196
open Subgroup

variable {G : Type*} [Group G]

def profClose (H : Subgroup G) : Subgroup G :=
  ⨅ K : FiniteIndexNormalSubgroup G, K.toSubgroup ⊔ H

lemma prof_le (H : Subgroup G) (K : FiniteIndexNormalSubgroup G) :
    profClose H ≤ K.toSubgroup ⊔ H :=
  iInf_le (fun L : FiniteIndexNormalSubgroup G => L.toSubgroup ⊔ H) K

lemma law_profClose [Group.ResiduallyFinite G] {H : Subgroup G}
    (h : HasLaw H) : HasLaw (profClose H) := by
  obtain ⟨w, hw, he⟩ := h
  refine ⟨w, hw, fun f hf => Group.eq_one_of_forall_finiteIndexNormalSubgroup _ ?_⟩
  intro K
  let q := QuotientGroup.mk' K.toSubgroup
  have : ∀ i, ∃ y ∈ H, q (f i) = q y := by
    intro i
    obtain ⟨k, hk, y, hy, hky⟩ := mem_sup_of_normal_left.mp (prof_le H K (hf i))
    refine ⟨y, hy, ?_⟩
    have hq : q k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    rw [← hky, map_mul, hq, one_mul]
  choose g hg heq using this
  have hext : q.comp (FreeGroup.lift f) = q.comp (FreeGroup.lift g) := by
    apply FreeGroup.ext_hom
    intro a
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using heq a
  apply (QuotientGroup.eq_one_iff (N := K.toSubgroup) _).mp
  change q.comp (FreeGroup.lift f) w = 1
  rw [hext, MonoidHom.comp_apply, he g hg, map_one]

lemma separate_list (H : Subgroup G) (s : List G) (h : ∀ a ∈ s, a ∉ profClose H) :
    ∃ K : FiniteIndexNormalSubgroup G, ∀ a ∈ s, a ∉ K.toSubgroup ⊔ H := by
  induction s with
  | nil => exact ⟨.ofSubgroup ⊤, by simp⟩
  | cons a l ih =>
    obtain ⟨K, hK⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    simp only [profClose, mem_iInf, not_forall] at ha
    obtain ⟨J, hJ⟩ := ha
    refine ⟨J ⊓ K, fun b hb hmem => ?_⟩
    rcases List.mem_cons.mp hb with rfl | ht
    · exact hJ ((sup_le_sup_right (inf_le_left : J.toSubgroup ⊓ K.toSubgroup ≤ _) H) hmem)
    · exact hK b ht ((sup_le_sup_right (inf_le_right : J.toSubgroup ⊓ K.toSubgroup ≤ _) H) hmem)

lemma fresh_power (D : Subgroup G) {x : G} (h : ∀ n : ℕ, 0 < n → x ^ n ∉ D) (s : List G) :
    ∃ n : ℕ, ∀ a ∈ s, (x ^ n)⁻¹ * a ∉ D := by
  let q : G → G ⧸ D := fun a => a
  let g : ℕ → G ⧸ D := fun n => q (x ^ n)
  have aux (m n : ℕ) (hmn : m < n) (he : g m = g n) : False := by
    have he' := (QuotientGroup.eq (s := D) (a := x ^ m) (b := x ^ n)).mp he
    apply h (n-m) (Nat.sub_pos_of_lt hmn)
    rwa [show x ^ n = x ^ m * x ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn.le],
      inv_mul_cancel_left] at he'
  have hi : Function.Injective g := by
    intro m n he
    rcases lt_trichotomy m n with ht | ht | ht
    · exact (aux m n ht he).elim
    · exact ht
    · exact (aux n m ht he.symm).elim
  obtain ⟨_, ⟨n,rfl⟩, hn⟩ :=
    (Set.infinite_range_of_injective hi).exists_notMem_finite ((s.finite_toSet).image q)
  refine ⟨n, fun a ha hmem => hn ⟨a, ha, ?_⟩⟩
  exact ((QuotientGroup.eq (s := D)).mpr hmem).symm
end K196

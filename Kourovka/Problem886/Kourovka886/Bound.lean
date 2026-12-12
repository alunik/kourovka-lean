import Kourovka886.Escape

open Set Topology
open scoped Pointwise
namespace Charin

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- One compact set meets a positive power of each element within m steps. -/
def Hits (G : Type*) [Group G] [TopologicalSpace G] (m : ℕ) : Prop :=
  ∃ T : Set G, IsCompact T ∧ ∀ g : G, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ g^i ∈ T

theorem first_bound (iso : Isolates G) {U : Subgroup G} (uo : IsOpen (U : Set G))
    (uc : IsCompact (U : Set G)) {n : ℕ} (hn : 0 < n)
    (hw : ∀ x y : G, eng n x y ∈ U) : Hits G n := by
  obtain ⟨K,_,C,hC,hg⟩ := iso U uo uc n hn
  refine ⟨C,hC,fun g => ?_⟩
  by_contra! he
  obtain ⟨k,_,hk,h⟩ := hg g he
  exact eng_escape U g k hk n h (hw k g)

omit [TopologicalSpace G] in
private theorem powers_diff (K : Subgroup G) [K.Normal] {k : G} (hk : k ∈ K)
    (g : G) (i : ℕ) : g^i * ((k*g)^i)⁻¹ ∈ K := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' K _ = 1
  have h : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
  rw [map_mul, map_inv, map_pow, map_pow, map_mul, h, one_mul, mul_inv_cancel]

variable [IsTopologicalGroup G]

/-- Induction on the proposed bound, using an enlarged compact set for the
strictly smaller bound. -/
theorem no_bound (nc : ¬ IsCompact (univ : Set G)) (ex : Exhaust G)
    (iso : Isolates G) (m : ℕ) : ¬ Hits G m := by
  induction m with
  | zero =>
    rintro ⟨_,_,h⟩
    obtain ⟨i,h1,h2,_⟩ := h 1
    omega
  | succ s ih =>
    rintro ⟨T,hT,h⟩
    obtain ⟨U,uo,uc,ht⟩ := ex T hT
    have pos : 0 < s := by
      by_contra! hzero
      apply nc
      have hall : T = univ := by
        apply eq_univ_of_forall
        intro x
        obtain ⟨i,hi,hi',hx⟩ := h x
        rwa [show i = 1 by omega, pow_one] at hx
      rwa [← hall]
    obtain ⟨K,hK,C,hC,hg⟩ := iso U uo uc s pos
    have := hK.1
    apply ih
    refine ⟨C ∪ ((K : Set G) * (U : Set G)),hC.union (hK.2.mul uc), fun g => ?_⟩
    by_contra! he
    obtain ⟨k,hk,hku,hshift⟩ := hg g (fun i hi hj hgc => he i hi hj (Or.inl hgc))
    have last (x : G) (avoid : ∀ i : ℕ, 1 ≤ i → i ≤ s → x^i ∉ U) : x^(s+1) ∈ U := by
      obtain ⟨i,hi,hj,hx⟩ := h x
      have hnt : ¬ i ≤ s := fun hsi => avoid i hi hsi (ht hx)
      rw [← show i = s+1 by omega]
      exact ht hx
    have gmem : g^(s+1) ∈ U := by
      apply last
      intro i hi hj hm
      exact he i hi hj (Or.inr ⟨1,K.one_mem,_,hm,one_mul _⟩)
    have kmem : (k*g)^(s+1) ∈ U := by
      apply last
      intro i hi hj hm
      exact he i hi hj (Or.inr ⟨_,powers_diff K hk g i,_,hm,inv_mul_cancel_right _ _⟩)
    exact pow_escape U g k hku s hshift (U.mul_mem kmem (U.inv_mem gmem))

end Charin

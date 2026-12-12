import K1618.MaxCyclic
import K1618.MaxSmall
import K1618.MaxWitness
import K1618.Dominance

/-! The maximal ordered quotient has the exact derived length and a unique
nontrivial proper relatively convex normal subgroup. -/

namespace K1618
open MaxQuot

variable {G : Type} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

theorem max_result {m : ℕ} {h t T : G} (r : ShiftResult m h t T) : Answer (m+2) := by
  let s := t*h*t⁻¹
  let w := (doubleConj s)^[m+2] h
  have hw : w ≠ 1 := iter_ne _ r.ne _
  obtain ⟨N,had,hwN,hmax⟩ := maximal_kernel w hw
  have hn := had.1
  let q := QuotientGroup.mk' N
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hwq : q w ≠ 1 := mt (QuotientGroup.eq_one_iff w).mp hwN
  have hg := generated_quotient r.gen q hs
  refine ⟨G ⧸ N, inferInstance, ⟨q h,q t,hg⟩, ?_, ?_, ?_⟩
  · rw [← derived_image q hs, r.upper, Subgroup.map_bot]
  · change Subgroup.derivedSeries (G ⧸ N) (m+1) ≠ ⊥
    rw [← derived_image q hs]
    intro he
    have hmem : q w ∈ (Subgroup.derivedSeries G (m+1)).map q :=
      Subgroup.mem_map.mpr ⟨w,r.witness,rfl⟩
    rw [he, Subgroup.mem_bot] at hmem
    exact hwq hmem
  · obtain ⟨ord,l,rgt⟩ := quotient_order had
    have hh : q h ≠ 1 := by
      intro hq
      exact hwN (iter_mem (s := s) (m+2) ((QuotientGroup.eq_one_iff h).mp hq))
    have hd : ∀ k : ℕ, |q h|ₘ ^ k < |q t|ₘ := by
      apply dominance (T := q T) hh hg
      simpa only [doubleConj, map_mul, map_inv] using congrArg q r.grow
    have ht : 1 < |q t|ₘ := by simpa using hd 0
    let H := small (q t) ht
    have hH : q h ∈ H := hd
    have hN : H.Normal := small_normal ht hg hH
    have hproper : H ≠ ⊤ := small_proper ht
    have hconv : RelConvex H := ⟨ord,l,rgt,small_convex _ ht⟩
    refine ⟨H, ⟨?_,hproper,hN,hconv⟩, ?_⟩
    · intro e
      rw [e, Subgroup.mem_bot] at hH
      exact hh hH
    · rintro J ⟨hjb,hjp,hjn,hjc⟩
      have hjh : q h ∈ J := forced_in_image (N := N) (s := s) (x := h) (k := m+2)
        hmax J hjb hjc
      exact (eq_normalClosure hg J hjp hjc hjh).trans
        (eq_normalClosure hg H hproper hconv hH).symm

end K1618

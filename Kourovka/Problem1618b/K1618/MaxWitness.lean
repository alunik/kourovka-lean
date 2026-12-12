import K1618.Target
import K1618.MaxOrder

/-! Products of conjugates detect the surviving generator in all ordered images. -/
namespace K1618.MaxQuot

variable {G : Type} [Group G]

theorem double_ne [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (s : G) {x : G} (hx : x ≠ 1) : doubleConj s x ≠ 1 := by
  have hm : StrictMono (MulAut.conj s) := by
    intro a b hab
    exact mul_lt_mul_left (mul_lt_mul_right hab s) s⁻¹
  rcases lt_or_gt_of_ne hx with h|h
  · have h' : MulAut.conj s x < 1 := by simpa using hm h
    exact ne_of_lt (show x * MulAut.conj s x < 1 by
      simpa using mul_lt_mul_of_lt_of_le h h'.le)
  · have h' : 1 < MulAut.conj s x := by simpa using hm h
    exact ne_of_gt (show 1 < x * MulAut.conj s x by
      simpa using mul_lt_mul_of_lt_of_le h h'.le)

theorem iter_ne [LinearOrder G] [MulLeftMono G] [MulRightMono G]
    (s : G) {x : G} (hx : x ≠ 1) (k : ℕ) : (doubleConj s)^[k] x ≠ 1 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact double_ne _ ih

theorem map_iter {Y : Type} [Group Y] (q : G →* Y) (s x : G) (k : ℕ) :
    q ((doubleConj s)^[k] x) = (doubleConj (q s))^[k] (q x) := by
  have e : Function.Semiconj q (doubleConj s) (doubleConj (q s)) := by
    intro a
    simp only [doubleConj, map_mul, map_inv]
  exact e.iterate_right k x

theorem iter_mem {N : Subgroup G} {s x : G} (k : ℕ) (hx : x ∈ N) [N.Normal] :
    (doubleConj s)^[k] x ∈ N := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact N.mul_mem ih (Subgroup.Normal.conj_mem _ ih _)

theorem forced {N : Subgroup G} (hN : Admissible N) {s x : G} {k : ℕ}
    (hw : (doubleConj s)^[k] x ∈ N) : x ∈ N := by
  have hnorm := hN.1
  obtain ⟨o,l,r⟩ := quotient_order hN
  by_contra h
  have hn : QuotientGroup.mk' N x ≠ 1 := mt (QuotientGroup.eq_one_iff x).mp h
  have he : QuotientGroup.mk' N ((doubleConj s)^[k] x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hw
  rw [map_iter] at he
  exact iter_ne _ hn k he

/-- In the maximal quotient, every nontrivial relatively convex normal subgroup
contains the image of the first generator. Each such subgroup supplies its own order. -/
theorem forced_in_image {N : Subgroup G} [N.Normal] {s x : G} {k : ℕ}
    (hmax : ∀ L, Admissible L → N ≤ L → (doubleConj s)^[k] x ∉ L → L ≤ N)
    (J : Subgroup (G ⧸ N)) [J.Normal] (hj : J ≠ ⊥) (hc : RelConvex J) :
    QuotientGroup.mk' N x ∈ J := by
  obtain ⟨o,l,r,hc⟩ := hc
  let q := QuotientGroup.mk' N
  have had := comap_convex q J hc
  have hle : N ≤ J.comap q := by
    intro a ha
    change q a ∈ J
    have hqa : q a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [hqa]
    exact J.one_mem
  change x ∈ J.comap q
  apply forced (s := s) (k := k) had
  by_contra h
  have hsub := hmax _ had hle h
  apply hj
  apply (J.eq_bot_iff_forall).mpr
  intro a ha
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N a
  exact (QuotientGroup.eq_one_iff b).mpr (hsub ha)

end K1618.MaxQuot

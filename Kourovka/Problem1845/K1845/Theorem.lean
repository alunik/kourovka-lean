import K1845.Long
import K1845.Short
import K1845.Count
import K1845.Finish

/-! A quantitative answer to Kourovka 18.45 for all finite p-groups of maximal class. -/
namespace K1845
open Subgroup
universe u
variable {G : Type u} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime]

theorem MaxClass.bound (h : MaxClass G p n) :
    Subgroup.derivedSeries G (4 * (Nat.log 2 (Nat.card (family G) + 2) + 1) + 2) = ⊥ := by
  obtain ⟨f,hlo,hcap,he⟩ := h.depths
  have v : Values G n f := ⟨hlo,hcap,he⟩
  have jump : ∀ b, 2 ≤ b → f b < n → f b < f (b+p+1) := by
    intro b hb hn
    have hh := h.slope v b hb hn
    have hle := long_jump h hb hn (he b) (by omega) (fun hy => h.windows hb (by omega))
    rw [he] at hle
    exact h.termIndex (hlo _) (by omega : f b + 1 ≤ n) hle
  have hs : 1 ≤ Nat.card (family G) := family_pos
  obtain ⟨a,ha,ha',hstop⟩ := counting f n p _ (h.increasing v) hs (h.count_bound v)
    (h.slope v) hcap jump (h.short v hs (h.count_bound v))
  apply finish ha (hlo a) ha' (he a)
  rcases hstop with ef|ef
  · left
    rw [ef, h.last]
  · right
    rw [he, ef, h.last]

theorem answer : Question.{u} := by
  intro G _ _ p n hp hc hn
  have : Group.IsNilpotent G := (IsPGroup.of_card hc).isNilpotent
  have hlast : L G n = ⊥ := by
    unfold L
    rw [← hn]
    exact Subgroup.lowerCentralSeries_nilpotencyClass
  change Subgroup.derivedSeries G (4 * (Nat.log 2 (Nat.card (family G) + 2) + 1) + 2) = ⊥
  by_cases hbig : 3 ≤ n
  · have hprior : L G (n-1) ≠ ⊥ := by
      unfold L
      rw [Ne, Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, hn]
      omega
    exact (show MaxClass G p n from ⟨hbig,hc,hlast,hprior⟩).bound
  · have h2 : Subgroup.derivedSeries G 1 ≤ ⊥ :=
      (show Subgroup.derivedSeries G 1 ≤ L G 2 from le_rfl).trans
        ((antiL (by omega : n ≤ 2)).trans hlast.le)
    exact eq_bot_iff.mpr ((Subgroup.derivedSeries_antitone G (by omega)).trans h2)

end K1845
#print axioms K1845.answer

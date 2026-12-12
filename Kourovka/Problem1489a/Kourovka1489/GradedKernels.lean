import Kourovka1489.GradedMod
import Kourovka1489.GradedTransition

/-! A group-theoretic bound on the number of distinct lower central transition kernels. -/

namespace Kourovka1489.Graded

open Finset
open scoped Classical commutatorElement

variable {G : Type*} [Group G] {p i : ℕ}

theorem reduce_symb_eq_zero_iff (h : Elementary G p i) {x : G} (hx : x ∈ gamma G i) :
    reduce G p (symb hx) = 0 ↔ x ∈ gamma G (i+1) := by
  change embed G p i (proj hx) = 0 ↔ _
  rw [← symb_eq_zero hx, symb, ← map_zero (embed G p i),
    (embed_injective h).eq_iff, ← map_zero (DirectSum.of (Gr G) i),
    (DirectSum.of_injective (β := Gr G) i).eq_iff]

theorem transitionKernel_eq [Fact p.Prime] (h : Elementary G p (i+1)) :
    transitionKernel G i =
      (first p) ⁻¹' (Jacobi.gradeKernel (gen G p) (W G p (i+1)) : Set (W G p 1)) := by
  ext g
  change (∀ x ∈ gamma G i, ⁅x,g⁆ ∈ gamma G (i+2)) ↔
    first p g ∈ Jacobi.gradeKernel (gen G p) (W G p (i+1))
  rw [Jacobi.mem_gradeKernel]
  have he (x : G) (hx : x ∈ gamma G i) :
      ⁅reduce G p (symb hx), gen G p (first p g)⁆ = 0 ↔ ⁅x,g⁆ ∈ gamma G (i+2) := by
    have hg : g ∈ gamma G 0 := Subgroup.mem_top _
    change ⁅reduce G p (symb hx), reduce G p (symb hg)⁆ = 0 ↔ _
    rw [reduce_lie, lie_symb hx hg]
    exact reduce_symb_eq_zero_iff h (cmem (i := i) (j := 0) hx hg)
  constructor
  · intro h v hv
    obtain ⟨x,hx,rfl⟩ := (mem_W_iff _).mp hv
    exact (he x hx).mpr (h x hx)
  · intro h x hx
    exact (he x hx).mp (h _ (reduce_mem_W p hx))

/-- The two-step centralizers along a block of p^r consecutive singleton factors
ending just before a wide factor. All indices in this statement use the zero-based
group convention of Series. -/
theorem card_transitionKernel (G : Type*) [Group G] [Finite G] {p r j : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (hp : Odd p) (hj : p ^ r ≤ j)
    (hlines : ∀ i, j - p ^ r ≤ i → i < j → width G p i = 1)
    (hwide : 2 ≤ width G p j) :
    ((Ico 1 (p ^ r)).image fun k => transitionKernel G (j-1-k)).card ≤
      Digits.bound r ((Ico 1 (p ^ r)).filter fun n => 2 ≤ width G p n).card := by
  let : Group.IsNilpotent G := hG.isNilpotent
  have hp' : p.Prime := Fact.out
  have hpos : 0 < p ^ r := pow_pos hp'.pos _
  have hel : Elementary G p (j - p ^ r) :=
    elementary_of_line hp' hG (hlines _ le_rfl (by omega))
  have hlines' : ∀ i, j + 1 - p ^ r ≤ i → i < j + 1 →
      Module.finrank (ZMod p) (W G p i) = 1 := by
    rintro (_ | i) hi hi'
    · omega
    rw [finrank_eq_width hG (hel.mono (j := i) (by omega))]
    exact hlines _ (by omega) (by omega)
  have hwide' : 2 ≤ Module.finrank (ZMod p) (W G p (j+1)) := by
    rw [finrank_eq_width hG (hel.mono (j := j) (by omega))]
    exact hwide
  let f := fun k => Jacobi.gradeKernel (gen G p) (W G p (j+1-1-k))
  let pull := fun S : Submodule (ZMod p) (W G p 1) => (first p) ⁻¹' (S : Set (W G p 1))
  have himg : ((Ico 1 (p ^ r)).image fun k => transitionKernel G (j-1-k)) =
      ((Ico 1 (p ^ r)).image f).image pull := by
    rw [Finset.image_image]
    apply image_congr
    intro k hk
    obtain ⟨_, hlt⟩ := mem_Ico.mp hk
    change transitionKernel G (j-1-k) = pull (Jacobi.gradeKernel (gen G p) (W G p (j+1-1-k)))
    rw [show j+1-1-k = j-1-k+1 by omega]
    exact transitionKernel_eq (hel.mono (j := j-1-k+1) (by omega))
  have hcount := Jacobi.grade_kernel_bound (r := r) (j := j+1) hp (gen G p)
    (W G p) (generated G p) (by omega) hlines' hwide'
  rw [himg]
  refine card_image_le.trans (hcount.trans ?_)
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨hn,hf⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,hf.trans (finrank_le_width hG n)⟩

end Kourovka1489.Graded

import Kourovka1490.DiamondObstruction
import Kourovka1490.Statement
import Kourovka1489.GradedMod

/-!
# The first double in a finite p-group

The width function is indexed from zero, while j is the positive degree
of the first double. We use the companion construction of the graded Lie
algebra. Only layers from degree two onwards need an injective reduction.
-/

namespace Kourovka1490.Diamond

open Kourovka1489 Kourovka1489.Graded
open scoped commutatorElement

variable {G : Type*} [Group G] {p i j n : ℕ}

lemma symb_zero {x : G} (hx : x ∈ gamma G i) (he : Elementary G p i) :
    reduce G p (symb hx) = 0 ↔ x ∈ gamma G (i+1) := by
  constructor
  · intro e
    have e' : embed G p i (proj hx) = embed G p i 0 := by rw [map_zero]; exact e
    have h := embed_injective he e'
    apply (symb_eq_zero hx).mp
    rw [symb,h,map_zero]
  · intro h
    rw [(symb_eq_zero hx).mpr h, map_zero]

lemma detect_iff [Fact p.Prime] (hi : Elementary G p i) :
    Detect G i ↔ Detects (W G p) (i+1) := by
  constructor
  · intro hd u hu h
    obtain ⟨x,hx,rfl⟩ := (mem_W_iff u).mp hu
    apply (symb_zero hx hi).mpr
    apply hd x hx
    intro y
    have hy : y ∈ gamma G 0 := Subgroup.mem_top y
    have e := h _ (reduce_mem_W p hy)
    rw [reduce_lie, lie_symb hx hy] at e
    exact (symb_zero (cmem hx hy) hi.next).mp e
  · intro hd x hx h
    apply (symb_zero hx hi).mp
    apply hd _ (reduce_mem_W p hx)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (mem_W_iff z).mp hz
    rw [reduce_lie, lie_symb hx hy]
    exact (symb_zero (cmem hx hy) hi.next).mpr (h y)

lemma group_grades (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] :
    Grades (W G p) := by
  constructor
  · intro i hi u hu z hz
    exact (generated G p).step i hi u hu ⟨z,hz⟩
  · intro i hi S h
    rw [(generated G p).next i hi]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,z,rfl⟩
    exact h u hu z.val z.property

variable [Finite G]

lemma group_pattern [Fact p.Prime] (hg : IsPGroup p G) (hn : 5 ≤ n)
    (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < n+1 → width G p i = 1)
    (hd : width G p (n+1) = 2) :
    Pattern (W G p) n := by
  have h1 := elementary_of_line (Fact.out : p.Prime) hg (hs 1 le_rfl (by omega))
  refine ⟨group_grades G p,hn,(finrank_le_width hg 0).trans_eq hfirst,?_,?_⟩
  · rintro (_|i) hi hi'
    · omega
    rw [finrank_eq_width hg (h1.mono (by omega : 1 ≤ i)), hs i (by omega) (by omega)]
  · rw [finrank_eq_width hg (h1.mono (by omega : 1 ≤ n+1)), hd]

/-- A failure of detection at the first double forces the full extra
vanishing diagonal needed by the class-count argument. -/
theorem radical_diagonal (hp : p.Prime) (hg : IsPGroup p G)
    (hj : 7 ≤ j) (hlt : j < 2*p) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : width G p (j-1) = 2) (hbad : ¬ Detect G (j-1)) :
    ∀ i, 1 ≤ i → i < (j-1)/2 → ⁅gamma G i, gamma G (j-i-1)⁆ ≤ gamma G (j+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2, by omega⟩
  have P := group_pattern hg (by omega : 5 ≤ n) hfirst hs hd
  obtain ⟨X,Y,a⟩ := P.exists_adapted hlt
  have h1 := elementary_of_line hp hg (hs 1 le_rfl (by omega))
  have hb : ¬ Detects (W G p) (n+2) :=
    mt (detect_iff (h1.mono (by omega : 1 ≤ n+1))).mpr hbad
  intro i hi hi'
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have e := a.radical hlt hb hi (by omega : 1 ≤ n+2-i-1) (by omega)
    (reduce_mem_W p hx) (reduce_mem_W p hy)
  rw [reduce_lie, lie_symb hx hy] at e
  have h := (symb_zero (cmem hx hy) (h1.mono (by omega))).mp e
  rwa [show i+(n+2-i-1)+1+1 = n+2+1 by omega] at h

/-- The first nondegenerate double with three following degrees. -/
theorem group_alternatives (hp : p.Prime) (hp2 : 2 < p) (hg : IsPGroup p G)
    (hj : 7 ≤ j) (hlt : j < 2*p) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : width G p (j-1) = 2) (hdet : Detect G (j-1))
    (dl : width G p j = 1) (dl' : width G p (j+1) = 1)
    (dl'' : 0 < width G p (j+2)) :
    j = p ∨ j+1 = 2*p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2, by omega⟩
  have P := group_pattern hg (by omega : 5 ≤ n) hfirst hs hd
  have h1 := elementary_of_line hp hg (hs 1 le_rfl (by omega))
  have h := (detect_iff (h1.mono (by omega : 1 ≤ n+1))).mp hdet
  apply P.alternatives hlt hp2 h
  · rw [finrank_eq_width hg (h1.mono (by omega : 1 ≤ n+2))]
    exact dl
  · rw [finrank_eq_width hg (h1.mono (by omega : 1 ≤ n+3))]
    exact dl'
  · rw [finrank_eq_width hg (h1.mono (by omega : 1 ≤ n+4))]
    exact dl''

end Kourovka1490.Diamond

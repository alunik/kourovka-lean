import Kourovka1489.ThreeOdd
import Kourovka1489.ThreeFusion
import Kourovka1489.ThreeSkew

/-!
# Repeated gaps of three in the lower central series

The group widths and free double indices start at zero. Discarding the
first double gives a predecessor singleton for each test. The final
statement has no auxiliary Lie hypotheses.
-/

namespace Kourovka1489.Three

open Actions Weights Finset

variable (G : Type*) [Group G] [Finite G] {p b m i j : ℕ} {f : ℕ → ℕ}

/-- The bracket data at a free double, with arbitrary neighboring
predecessor vectors on the two singleton lines. -/
theorem site [Fact p.Prime] (hG : IsPGroup p G) (hf : Profile G p f)
    (hw : width G p 0 = 2) (hj : 1 ≤ j)
    (hd : j ∈ doublesAt G p f b) (hd' : j+3 ∈ doublesAt G p f b)
    (hs : width G p (j+1) = 1) (hs' : width G p (j+2) = 1)
    {u v z z' : Graded.ModLie G p} (P : Generators (Graded.W G p) u v)
    (hm : z ∈ Graded.W G p j) (hn : z ≠ 0)
    (hm' : z' ∈ Graded.W G p (j+3)) (hn' : z' ≠ 0) :
    ∃ T : Gap (ZMod p) (Graded.ModLie G p) u v, Good T ∧ T.h = z ∧ T.nextH = z' := by
  let : ∀ n, Module.Finite (ZMod p) (Graded.W G p n) := Graded.finite_grades hG
  obtain ⟨h₁,h₂,_⟩ := double_interval G Fact.out hG hf hd hd' (Nat.le_succ j) (by omega)
  have hfree := h₂.trans h₁.symm
  have hlarge := (Graded.finrank_free_double hG hf hj hd).ge
  have hcov := Graded.cover_free_double hG hf hj hd
  have hdet := Graded.detect_free_double hG hf hd hs hfree
  have inc : Incoming (Graded.W G p) u v (j+1) := by
    apply P.incoming hlarge
    rw [Nat.add_sub_cancel]
    exact hcov
  have broad := P.broad inc hdet
  obtain ⟨e,hem,hen⟩ := Graded.exists_ne_zero_of_singleton hG hs
  refine exists_gap (Graded.homogeneous G p) P broad
    ((Graded.finrank_le_width hG _).trans hs.le)
    ((Graded.finrank_le_width hG _).trans hs'.le)
    hm hn hem hen hm' hn' (Graded.active_of_singleton (i := j+1) hG hs') ?_
  cases j with
  | zero => omega
  | succ j => exact nonsymmetric hG hf hw hd hs hfree hm hn P

/-- A run of 2*m + 6 free doubles at spacing three, with intervening
singletons, forces all odd Lie degrees through 2*m+1 to have width ≥ 2.
The corresponding group indices are 0, 2, ..., 2*m. -/
theorem odd_widths (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hchar : 5 < p) (hw : width G p 0 = 2) (h₄ : width G p 3 ≤ 2) (h₅ : width G p 4 ≤ 2)
    (hb : ∀ k ≤ 2*m+5, i+k*3 ∈ doublesAt G p f b)
    (hs : ∀ k ≤ 2*m+4, ∀ q ≤ 1, width G p (i+k*3+1+q) = 1) :
    ∀ n ≤ m, 2 ≤ width G p (2*n) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : ∀ n, Module.Finite (ZMod p) (Graded.W G p n) := Graded.finite_grades hG
  obtain ⟨u,v,P⟩ := exists_generators ((Graded.finrank_le_width hG 0).trans hw.le)
  have hz' (k : ℕ) (hk : k ≤ 2*m+4) :
      ∃ z ∈ Graded.W G p (i+(k+1)*3), z ≠ 0 := by
    rw [show i+(k+1)*3 = i+k*3+1+1+1 by omega]
    exact Graded.exists_ne_zero_of_singleton hG (hs k hk 1 le_rfl)
  choose! z hz hn using hz'
  have ht (k : ℕ) (hk : k ≤ 2*m+3) :
      ∃ T : Gap (ZMod p) (Graded.ModLie G p) u v,
        Good T ∧ T.h = z k ∧ T.nextH = z (k+1) := by
    have hd := hb (k+2) (by omega)
    have hm := hz (k+1) (by omega)
    rw [show i+(k+2)*3 = i+(k+1)*3+3 by omega] at hd hm
    exact site G hG hf hw (by omega : 1 ≤ i+(k+1)*3)
      (hb (k+1) (by omega)) hd
      (hs (k+1) (by omega) 0 (by decide)) (hs (k+1) (by omega) 1 le_rfl)
      P (hz k (by omega)) (hn k (by omega)) hm (hn (k+1) (by omega))
  let : Nonempty (Gap (ZMod p) (Graded.ModLie G p) u v) :=
    ⟨(ht 0 (by omega)).choose⟩
  have htCopy := ht
  choose! T hT ht₁ ht₂ using htCopy
  intro n hn'
  refine le_trans (odd_rank (m := m) hchar (Graded.homogeneous G p) P.x P.y
    ((Graded.finrank_le_width hG _).trans h₄)
    ((Graded.finrank_le_width hG _).trans h₅) T hT ?_ n hn')
    (Graded.finrank_le_width hG (2*n))
  intro k hk
  exact (ht₂ k hk.le).trans (ht₁ (k+1) hk).symm

end Kourovka1489.Three

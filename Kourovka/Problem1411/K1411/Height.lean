import K1411.Basic

noncomputable section
namespace K1411
open Matrix Polynomial

theorem mul_entry {A : Type} [CommRing A] (a b : SL₂ A) (i j : Fin 2) :
    (a*b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  change (a.val * b.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

def borel : Subgroup P where
  carrier := {g | Utri g}
  one_mem' := by change (1 : P) 1 0 = 0; simp
  mul_mem' := by
    intro a b ha hb
    change a 1 0 = 0 at ha
    change b 1 0 = 0 at hb
    change (a*b) 1 0 = 0
    rw [mul_entry, ha, hb]; simp
  inv_mem' := by
    intro g h
    change g 1 0 = 0 at h
    change (g⁻¹) 1 0 = 0
    simp [Matrix.adjugate_fin_two, h]

lemma const_deg {g : P} (hg : g ∈ consts) (i j : Fin 2) : (g i j).natDegree = 0 := by
  obtain ⟨c,rfl⟩ := hg
  change (Polynomial.C (c i j)).natDegree = 0
  simp

lemma const_of_deg (g : P) (hg : ∀ i j, (g i j).natDegree = 0) : g ∈ consts := by
  refine ⟨smap (Polynomial.evalRingHom (0 : K)) g, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change Polynomial.C (Polynomial.eval 0 (g i j)) = g i j
  rw [eq_C_of_natDegree_eq_zero (hg i j)]
  simp

def Ready (g : P) : Prop := ∃ i, g i 0 ≠ 0 ∧ (g i 1).natDegree ≤ (g i 0).natDegree
def Raised (g : P) : Prop := ∃ i, (g i 0).natDegree < (g i 1).natDegree

lemma ready_const {g : P} (hg : g ∈ consts) : Ready g := by
  have hd := g.property
  rw [det_fin_two] at hd
  by_cases h : g 0 0 = 0
  · refine ⟨1, fun h' => ?_, by rw [const_deg hg, const_deg hg]⟩
    simp [h,h'] at hd
  · exact ⟨0,h,by rw [const_deg hg, const_deg hg]⟩

lemma raised_mul {g b : P} (hg : Ready g) (hb : b ∈ borel) (hn : b ∉ consts) :
    Raised (g*b) := by
  obtain ⟨i, hi, hd⟩ := hg
  have hz : b 1 0 = 0 := hb
  have he := b.property
  rw [det_fin_two, hz, mul_zero, sub_zero] at he
  have h0 : IsUnit (b 0 0) := ⟨⟨_, b 1 1, he, (mul_comm _ _).trans he⟩, rfl⟩
  have h1 : IsUnit (b 1 1) := ⟨⟨_, b 0 0, (mul_comm _ _).trans he, he⟩, rfl⟩
  have e0 := natDegree_eq_zero_of_isUnit h0
  have e1 := natDegree_eq_zero_of_isUnit h1
  have hp : 0 < (b 0 1).natDegree := by
    by_contra! h
    apply hn
    apply const_of_deg
    intro x y
    fin_cases x <;> fin_cases y
    · exact e0
    · exact Nat.eq_zero_of_le_zero h
    · change (b 1 0).natDegree = 0; rw [hz, natDegree_zero]
    · exact e1
  have hne : b 0 1 ≠ 0 := by intro h; simp [h] at hp
  have heq := natDegree_mul hi hne
  have hl : (g i 0 * b 0 0).natDegree ≤ (g i 0).natDegree := by
    simpa [e0] using (natDegree_mul_le (p := g i 0) (q := b 0 0))
  have hr : (g i 1 * b 1 1).natDegree ≤ (g i 1).natDegree := by
    simpa [e1] using (natDegree_mul_le (p := g i 1) (q := b 1 1))
  refine ⟨i, ?_⟩
  rw [mul_entry, hz, mul_zero, add_zero, mul_entry,
      natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega

lemma raised_not_const {g : P} (hr : Raised g) : g ∉ consts := by
  obtain ⟨i, h⟩ := hr
  intro hc
  rw [const_deg hc, const_deg hc] at h
  exact Nat.lt_irrefl _ h

lemma ready_mul {g c : P} (hg : Raised g) (hc : c ∈ consts) (hn : c ∉ borel) :
    Ready (g*c) := by
  obtain ⟨i,h⟩ := hg
  have hne : g i 1 ≠ 0 := by intro hh; simp [hh] at h
  have deg (j k : Fin 2) : (g i j * c j k).natDegree ≤ (g i j).natDegree := by
    simpa [const_deg hc] using (natDegree_mul_le (p := g i j) (q := c j k))
  have heq : ((g*c) i 0).natDegree = (g i 1).natDegree := by
    have hb : c 1 0 ≠ 0 := hn
    rw [mul_entry, natDegree_add_eq_right_of_natDegree_lt, natDegree_mul hne hb,
        const_deg hc, add_zero]
    rw [natDegree_mul hne hb, const_deg hc, add_zero]
    exact lt_of_le_of_lt (deg 0 0) h
  refine ⟨i, fun he => ?_, ?_⟩
  · rw [he, natDegree_zero] at heq; omega
  · rw [heq, mul_entry]
    exact (natDegree_add_le _ _).trans (max_le ((deg 0 1).trans h.le) (deg 1 1))

end K1411

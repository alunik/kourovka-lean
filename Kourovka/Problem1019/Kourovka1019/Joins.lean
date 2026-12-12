import Kourovka1019.Basic

/-! Binary joins in the two families. -/
set_option autoImplicit false
universe u
namespace Levchuk
variable {R : Type u} [NonUnitalRing R]

def plusSet (I J : Set R) : Set R := {s | ∃ i ∈ I, ∃ j ∈ J, s = i + j}
def prodSet (I J : Set R) : Set R := {s | ∃ i ∈ I, ∃ j ∈ J, s = circ i j}

theorem plusLie {I J : Set R} (i : LieSet I) (j : LieSet J) : LieSet (plusSet I J) := by
  refine ⟨⟨0, i.1, 0, j.1, by simp⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, i.2.1 _ ha, -b, j.2.1 _ hb, by abel⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, i.2.2.1 a ha c hc, b + d, j.2.2.1 b hb d hd, by abel⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ r
    refine ⟨bracket a r, i.2.2.2 a ha r, bracket b r, j.2.2.2 b hb r, ?_⟩
    simp only [bracket, add_mul, mul_add]
    abel

theorem swapThrough (h : Radical R) {I : Set R} (i : CircleNormal I)
    {x : R} (hx : x ∈ I) (b : R) : ∃ x' ∈ I, circ b x = circ x' b := by
  obtain ⟨s, hs, hs'⟩ := h b
  refine ⟨_, i.2.2.2 _ hx _ _ hs, ?_⟩
  rw [ca (circ b x) s, hs', circ_zero]

theorem prodNormal (h : Radical R) {I J : Set R}
    (i : CircleNormal I) (j : CircleNormal J) : CircleNormal (prodSet I J) := by
  refine ⟨⟨0, i.1, 0, j.1, by simp⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    obtain ⟨c', hc', he⟩ := swapThrough h i hc b
    refine ⟨_, i.2.1 a ha c' hc', _, j.2.1 b hb d hd, ?_⟩
    rw [ca a b, ← ca b c, he, ca c' b, ca a c']
  · rintro _ ⟨a, ha, b, hb, rfl⟩ t ht
    obtain ⟨u, hu, e⟩ := h a
    obtain ⟨v, hv, f⟩ := h b
    obtain ⟨u', hu', he⟩ := swapThrough h i (i.2.2.1 _ ha u hu) v
    refine ⟨u', hu', v, j.2.2.1 _ hb v hv, ?_⟩
    rw [← he]
    calc
      t = circ (circ v u) (circ (circ a b) t) := by rw [ca v u, ca a b t, ← ca u a, e, zero_circ, ← ca v b, f, zero_circ]
      _ = circ v u := by rw [ht, circ_zero]
  · rintro _ ⟨a, ha, b, hb, rfl⟩ r s e
    refine ⟨_, i.2.2.2 a ha r s e, _, j.2.2.2 b hb r s e, ?_⟩
    simp only [ca]
    rw [← ca s r, flipInv h e, zero_circ]

end Levchuk

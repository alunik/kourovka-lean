import K914.ChartBase
import K914.Local

/-! Finite subrings of a torsion chart. The proof uses the finite orbit of
the two generators under their commuting adjoint units. -/

set_option autoImplicit false
namespace K914.PairChart
variable {G : Type*} [Group G] {A B : Subgroup G}
  {R : Type*} [NonUnitalCommRing R] (C : PairChart A B R)

private theorem finite_pows {A : Type*} [Group A] {u : A} (h : IsOfFinOrder u) :
    (Set.range (fun n : ℕ => u ^ n)).Finite := by
  have hfin : Set.Finite (Subgroup.zpowers u : Set A) := Set.finite_coe_iff.mp h.finite_zpowers
  exact hfin.subset (by rintro _ ⟨n,rfl⟩; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

private theorem left_pow_mem {U : AddSubgroup R} {u : A}
    (hu : ∀ z ∈ U, C.left u z ∈ U) (n : ℕ) {z : R} (hz : z ∈ U) :
    C.left (u ^ n) z ∈ U := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ', map_mul]
    exact hu _ ih

private theorem stable_closure {s : Set R} {u : A} (hs : ∀ z ∈ s, C.left u z ∈ s) :
    ∀ z ∈ AddSubgroup.closure s, C.left u z ∈ AddSubgroup.closure s := by
  intro z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz => exact AddSubgroup.subset_closure (hs z hz)
  | zero => rw [map_zero]; exact (AddSubgroup.closure s).zero_mem
  | add z w _ _ iz iw => rw [map_add]; exact AddSubgroup.add_mem _ iz iw
  | neg z _ iz => rw [map_neg]; exact AddSubgroup.neg_mem _ iz

theorem finite_subring (D : NonUnitalSubring R)
    (hd : ∀ z ∈ D, IsOfFinAddOrder z) (ha : ∀ z ∈ D, IsOfFinOrder (C.a z : G))
    {x y : R} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ E : NonUnitalSubring R, E ≤ D ∧ Finite E ∧ x ∈ E ∧ y ∈ E := by
  have hax : IsOfFinOrder (C.a x) :=
    (PiElem.of_map A.subtype A.subtype_injective
      (π := Set.univ) (x := C.a x) ⟨ha x hx, fun _ _ _ => Set.mem_univ _⟩).1
  have hay : IsOfFinOrder (C.a y) :=
    (PiElem.of_map A.subtype A.subtype_injective
      (π := Set.univ) (x := C.a y) ⟨ha y hy, fun _ _ _ => Set.mem_univ _⟩).1
  let u := C.a x
  let v := C.a y
  have huv : Commute u v := by
    change C.a x * C.a y = C.a y * C.a x
    rw [← C.a_adj, ← C.a_adj, add_comm x y, mul_comm x y]
  let s : Set R := {z | ∃ (i j : ℕ) (w : R), (w = x ∨ w = y) ∧ C.left (u^i * v^j) w = z}
  have sf : s.Finite := by
    have hu : (Set.range (fun n : ℕ => u ^ n)).Finite := finite_pows hax
    have hv : (Set.range (fun n : ℕ => v ^ n)).Finite := finite_pows hay
    have hf := Set.Finite.image2 (fun a : A => fun w : R => C.left a w)
      (Set.Finite.image2 (· * ·) hu hv) ((Set.finite_singleton y).insert x)
    apply hf.subset
    rintro _ ⟨i,j,w,hw,rfl⟩
    exact ⟨_, ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩, w, by simpa using hw, rfl⟩
  have hd' (z : R) (hz : z ∈ D) : ∀ w ∈ D.toAddSubgroup, C.left (C.a z) w ∈ D.toAddSubgroup := by
    intro w hw
    rw [C.left_lift]
    exact D.add_mem hw (D.mul_mem hz hw)
  let T := AddSubgroup.closure s
  have sub : T ≤ D.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,j,w,hw,rfl⟩
    have hw' : w ∈ D.toAddSubgroup := by rcases hw with rfl|rfl <;> assumption
    rw [map_mul]
    exact C.left_pow_mem (hd' x hx) i (C.left_pow_mem (hd' y hy) j hw')
  have hu : ∀ z ∈ T, C.left u z ∈ T := by
    apply C.stable_closure
    rintro _ ⟨i,j,w,hw,rfl⟩
    exact ⟨i+1,j,w,hw,by rw [pow_succ', mul_assoc, map_mul]; rfl⟩
  have hv : ∀ z ∈ T, C.left v z ∈ T := by
    apply C.stable_closure
    rintro _ ⟨i,j,w,hw,rfl⟩
    exact ⟨i,j+1,w,hw,by rw [pow_succ', ← mul_assoc, (huv.pow_left i).eq, mul_assoc, map_mul]; rfl⟩
  have hm : ∀ z ∈ T, ∀ w ∈ T, z*w ∈ T := by
    intro z hz w hw
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i,j,t,ht,rfl⟩ := hz
      have ht' : t * w ∈ T := by
        have hc : C.left (C.a t) w ∈ T := by
          rcases ht with rfl|rfl
          · exact hu w hw
          · exact hv w hw
        rw [C.left_lift] at hc
        exact (T.add_mem_cancel_left hw).mp hc
      rw [mul_comm, ← C.left_mul, mul_comm w t, map_mul C.left]
      exact C.left_pow_mem hu i (C.left_pow_mem hv j ht')
    | zero => rw [zero_mul]; exact T.zero_mem
    | add z t _ _ iz it => rw [add_mul]; exact T.add_mem iz it
    | neg z _ iz => rw [neg_mul]; exact T.neg_mem iz
  let E : NonUnitalSubring R :=
    { carrier := T
      add_mem' := T.add_mem
      zero_mem' := T.zero_mem
      neg_mem' := T.neg_mem
      mul_mem' := fun h₁ h₂ => hm _ h₁ _ h₂ }
  have hfin : Finite T := by
    let : Finite s := sf
    change Finite (AddSubgroup.closure s)
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro z
    apply addOrderOf_pos_iff.mp
    rw [← addOrderOf_injective T.subtype T.subtype_injective z]
    exact (hd _ (sub z.property)).addOrderOf_pos
  refine ⟨E, sub, hfin, AddSubgroup.subset_closure (k := s) ?_,
    AddSubgroup.subset_closure (k := s) ?_⟩
  · exact ⟨0,0,x,Or.inl rfl,by simp⟩
  · exact ⟨0,0,y,Or.inr rfl,by simp⟩

end K914.PairChart


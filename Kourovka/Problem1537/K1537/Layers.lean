import K1537.MaxCent

namespace K1537
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- Elements centralizing L and commuting with A modulo L. -/
def relative (A L : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ cent L ∧ ∀ y ∈ A, ⁅x,y⁆ ∈ L}
  one_mem' := ⟨(cent L).one_mem, fun y _ => by simp⟩
  mul_mem' := by
    rintro x z ⟨hx,hx'⟩ ⟨hz,hz'⟩
    refine ⟨(cent L).mul_mem hx hz, fun y hy => ?_⟩
    rw [commutatorElement_mul_left_eq_conj_mul, ← mem_centralizer_iff.mp hx _ (hz' y hy),
        mul_inv_cancel_right]
    exact L.mul_mem (hz' y hy) (hx' y hy)
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨(cent L).inv_mem hx, fun y hy => ?_⟩
    have h : ⁅y,x⁆ ∈ L := by rw [← commutatorElement_inv]; exact L.inv_mem (hx' y hy)
    rw [commutatorElement_inv_left, mul_assoc, mem_centralizer_iff.mp hx _ h, inv_mul_cancel_left]
    exact h

lemma rel_le (A L : Subgroup G) : ⁅relative A L,A⁆ ≤ L :=
  commutator_le.mpr fun _ hx _ hy => hx.2 _ hy

lemma le_rel {A L U : Subgroup G} (h : U ≤ cent L) (h' : ⁅U,A⁆ ≤ L) :
    U ≤ relative A L :=
  fun _ hx => ⟨h hx, fun _ hy => h' (commutator_mem_commutator hx hy)⟩

lemma swap_cent {A B : Subgroup G} (h : A ≤ cent B) : B ≤ cent A :=
  le_centralizer_iff.mp h

lemma rotate_cent {A B C : Subgroup G} (h : ⁅B,C⁆ ≤ cent A) (h' : ⁅C,A⁆ ≤ cent B) :
    ⁅A,B⁆ ≤ cent C :=
  commutator_eq_bot_iff_le_centralizer.mp
    (commutator_commutator_eq_bot_of_rotate
      (commutator_eq_bot_iff_le_centralizer.mpr h)
      (commutator_eq_bot_iff_le_centralizer.mpr h'))

/-- The second central layer is controlled by two ordinary centralizers. -/
lemma layers_transfer {K A : Subgroup G} (h : K ≤ A)
    (hL : cent A = cent K) (hM : cent ⁅A,A⁆ = cent ⁅K,K⁆) :
    A ≤ relative (K ⊓ relative K (cent K)) (cent K) := by
  let V := K ⊓ relative K (cent K)
  have v : ⁅V,K⁆ ≤ cent K :=
    (commutator_mono_left inf_le_right).trans (rel_le K (cent K))
  have w : ⁅K,V⁆ ≤ cent K := (commutator_comm_le _ _).trans v
  have t : ⁅K,K⁆ ≤ cent V := rotate_cent w v
  have u : ⁅K,A⁆ ≤ cent V := by
    apply swap_cent
    exact (swap_cent t).trans (by rw [← hM]; exact cent_rev (commutator_mono_left h))
  exact le_rel (by rw [← hL]; exact le_double A) (rotate_cent (by rw [hL]; exact v) u)

lemma force_layer {K U : Subgroup G}
    (h : U ≤ relative (K ⊓ relative K (cent K)) (cent K)) :
    K ⊓ relative K (cent K) ≤ cent ⁅U,U⁆ := by
  let V := K ⊓ relative K (cent K)
  have h1 : ⁅U,V⁆ ≤ cent U :=
    (commutator_mono_left h).trans ((rel_le V (cent K)).trans
      (swap_cent (show U ≤ cent (cent K) from fun _ ha => (h ha).1)))
  exact swap_cent (rotate_cent h1 ((commutator_comm_le V U).trans h1))

lemma layer_contra {C K U : Subgroup G}
    (hk : K ≤ C) (hc : ¬ C ≤ cent C) (hh : Hyper K)
    (hl : cent K ≤ cent C)
    (hb : cent ⁅U,U⁆ ≤ cent C)
    (hu : U ≤ relative (K ⊓ relative K (cent K)) (cent K)) : False := by
  by_cases h : K ≤ cent K
  · have hkc : K ≤ cent C := h.trans hl
    exact hc ((swap_cent hkc).trans hl)
  have hp : K ⊓ cent K < K :=
    lt_of_le_not_ge inf_le_left (fun q => h (q.trans inf_le_right))
  obtain ⟨x,hx,hnot,_,hbr⟩ := hh _ hp
  have hrel : x⁻¹ ∈ relative K (cent K) := by
    refine ⟨le_double K (K.inv_mem hx), fun y hy => ?_⟩
    have hhx : br x (y⁻¹) ∈ cent K := (hbr (y⁻¹) (K.inv_mem hy)).2
    simpa only [commutatorElement_def, inv_inv, br] using hhx
  have hv : x ∈ K ⊓ relative K (cent K) :=
    ⟨hx,(relative K (cent K)).inv_mem_iff.mp hrel⟩
  exact hnot ⟨hx,cent_rev hk (hb (force_layer hu hv))⟩

end K1537

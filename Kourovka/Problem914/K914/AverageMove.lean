import K914.AverageGroup
import K914.AverageOrbit
import K914.AverageRatio
import K914.AverageCover

/-! # Averaging projected displacements on a finite matched pair -/

set_option autoImplicit false
namespace K914.Average
open PairOps

variable {G : Type*} [Group G] {ι : Type} {π : Set ℕ} {F : ι → Subgroup G}
variable {i j k : ι} {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NonUnitalCommRing R] {X Y : Subgroup G}
variable (h : Reduced π F)
variable (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))

noncomputable def dval (Q : Set ℕ) (a : G) (c : F k) : F k :=
  ⟨disp h Q k a c, disp_mem h Q c.property a⟩

variable (C : PairChart (F k) (F i) R) (hx : X ≤ F i)

noncomputable def op : X →* AddMonoid.End R :=
  C.right.comp (Subgroup.inclusion hx)

noncomputable def input (c : F k) : AddMonoid.End R :=
  1 - C.left c⁻¹

theorem dval_op (hki : k ≠ i) (a : X) (c : F k) {z : R} {σ : Set ℕ}
    (hz : AddPi σ z) :
    (C.left (dval h σ a c) - 1) z =
      op C hx a (input C c z) - input C c z := by
  obtain ⟨v,hv,he⟩ := h.act_swap hki c.property (hx a.property)
  let u := (Subgroup.inclusion hx) a
  have e := C.disp_primary_eq (fun _ hu => (h.torsion k _ hu).1)
    (u := c) (u' := ⟨_,h.act_mem k a c⟩) (v := u) (v' := ⟨v,hv⟩)
    (d := dval h σ a c) he rfl hz
  have hc : Commute (1 - C.left c⁻¹) (C.right u - 1) :=
    ((Commute.one_left _).sub_left (C.commute c⁻¹ u)).sub_right (Commute.one_right _)
  rw [e, hc.eq]
  rfl


include laws C hx in
theorem moved_equal [Finite X] (hki : k ≠ i) (hkj : k ≠ j) (hPX : IsPGroup p X)
    (hcent : ∀ g ∈ X, ∀ w ∈ jointKer {p}ᶜ (F k) (F i) (F j), Commute g w)
    (a b : X) (c e : F k)
    (hr : disp h {p}ᶜ k a c * (disp h {p}ᶜ k b e)⁻¹ ∈ jointKer {p}ᶜ (F k) (F i) (F j)) :
    disp h {p}ᶜ k a c = disp h {p}ᶜ k b e := by
  let d := dval h {p}ᶜ a c
  let f := dval h {p}ᶜ b e
  have hk := ((h.mem_jointKer laws _ hki hkj).mp hr).1
  suffices d = f from congrArg Subtype.val this
  apply eq_of_ratio_ker C (chart_torsion h C) d f hk
  intro z hz
  have hf : ∀ g : X, op C hx g ((C.left d - 1) z - (C.left f - 1) z) =
      (C.left d - 1) z - (C.left f - 1) z := by
    intro g
    exact ratio_fixed C d f (Subgroup.inclusion hx g)
      (hcent _ g.property _ hr).symm z
  have ed := dval_op h C hx hki a c hz
  have ef := dval_op h C hx hki b e hz
  dsimp only [d, f] at hf ⊢
  rw [ed, ef]
  simp only [ed, ef] at hf
  exact moved_fixed_eq hPX (op C hx) (hz.map (input C c)) (hz.map (input C e)) a b hf


include laws C hx in
theorem common_disp [Finite X] (hki : k ≠ i) (hkj : k ≠ j) (hPX : IsPGroup p X)
    (hcent : ∀ g ∈ X, ∀ w ∈ jointKer {p}ᶜ (F k) (F i) (F j), Commute g w)
    (hy : Y ≤ F j) (hs : Swap X Y) (hd : Disjoint X Y)
    (b : G) (hb : b ∈ Y) (c : F k) (a : X) :
    disp h {p}ᶜ k a c = disp h {p}ᶜ k a (h.act k b c) := by
  obtain ⟨f,hf⟩ := right_swap_equiv hs hd b hb
  let e : F k := ⟨_, h.act_mem k b c⟩
  have hperm (g : X) : dval h {p}ᶜ g c = dval h {p}ᶜ (f g) e := by
    obtain ⟨y, he, heq⟩ := hf g
    exact Subtype.ext (moved_equal h laws C hx hki hkj hPX hcent g (f g) c e
      (disp_ratio_ker h laws _ hki hkj c.property (hx g.property) (hy he)
        (hx (f g).property) (hy hb) heq))
  let d := dval h {p}ᶜ a c
  let d' := dval h {p}ᶜ a e
  have hker : PairKer {p}ᶜ (F k) (F i) ((d : G) * (d' : G)⁻¹) :=
    (laws k i hki).ker_mul (h.act_disp laws _ hki c.property (hx a.property))
      ((laws k i hki).ker_inv (h.act_disp laws _ hki e.property (hx a.property)))
  suffices d = d' from congrArg Subtype.val this
  apply eq_of_ratio_ker C (chart_torsion h C) d d' hker
  intro z hz
  dsimp only [d, d']
  rw [dval_op h C hx hki a c hz, dval_op h C hx hki a e hz]
  refine averaged_eq hPX (op C hx) (hz.map (input C c)) (hz.map (input C e)) f ?_ a
  intro g
  rw [← dval_op h C hx hki g c hz, ← dval_op h C hx hki (f g) e hz, hperm]

end K914.Average

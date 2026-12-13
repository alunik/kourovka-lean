import K228.LampAut
import K228.AlignQuot
import Mathlib.Data.Finsupp.Lex
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Group.Int

noncomputable section
namespace K228
universe u

namespace Lamp

variable {Q : Type u} [Group Q] [LinearOrder Q] [MulLeftMono Q]

abbrev Points (Q : Type u) := Colex (Q →₀ ℤ)

private def moveQ (q : Q) (z : Points Q) : Points Q :=
  toColex (Finsupp.domCongr (Equiv.mulLeft q) (ofColex z))

omit [LinearOrder Q] [MulLeftMono Q] in
private theorem moveQ_apply (q : Q) (z : Points Q) (r : Q) :
    ofColex (moveQ q z) r = ofColex z (q⁻¹ * r) := rfl

private theorem moveQ_lt (q : Q) : StrictMono (moveQ q) := by
  intro a b hab
  obtain ⟨i, h, hi⟩ := Finsupp.Colex.lt_iff.mp hab
  refine Finsupp.Colex.lt_iff.mpr ⟨q * i, ?_, ?_⟩
  · intro j hj
    change ofColex (moveQ q a) j = ofColex (moveQ q b) j
    rw [moveQ_apply, moveQ_apply]
    apply h
    simpa using mul_lt_mul_right hj q⁻¹
  · change ofColex (moveQ q a) (q * i) < ofColex (moveQ q b) (q * i)
    rw [moveQ_apply, moveQ_apply, inv_mul_cancel_left]
    exact hi

private def shift (q : Q) : Points Q ≃+o Points Q where
  toFun := moveQ q
  invFun := moveQ q⁻¹
  left_inv z := by
    apply ofColex.injective
    apply Finsupp.ext
    intro i
    simp [moveQ_apply]
  right_inv z := by
    apply ofColex.injective
    apply Finsupp.ext
    intro i
    simp [moveQ_apply]
  map_add' x y := by
    exact map_add (Finsupp.domCongr (Equiv.mulLeft q)) (ofColex x) (ofColex y)
  map_le_map_iff' := (moveQ_lt q).le_iff_le

private def act : Q →* (Points Q ≃+o Points Q) where
  toFun := shift
  map_one' := by
    apply OrderAddMonoidIso.ext
    intro z
    change moveQ 1 z = z
    apply ofColex.injective
    apply Finsupp.ext
    intro i
    simp [moveQ_apply]
  map_mul' q r := by
    apply OrderAddMonoidIso.ext
    intro z
    change moveQ (q * r) z = moveQ q (moveQ r z)
    apply ofColex.injective
    apply Finsupp.ext
    intro i
    simp [moveQ_apply, mul_assoc]

private def origin (Q : Type u) [Group Q] : Points Q :=
  toColex (Finsupp.single 1 1)

omit [MulLeftMono Q] in
private theorem origin_pos : 0 < origin Q := by
  refine Finsupp.Colex.lt_iff.mpr ⟨1, ?_, ?_⟩
  · intro j hj
    change (0 : ℤ) = (Finsupp.single (1 : Q) (1 : ℤ)) j
    exact (Finsupp.single_eq_of_ne hj.ne').symm
  · change (0 : ℤ) < (Finsupp.single (1 : Q) (1 : ℤ)) 1
    simp

private theorem expand {q : Q} (hq : 1 < q) : origin Q < act q (origin Q) := by
  have hm : act q (origin Q) = toColex (Finsupp.single q (1 : ℤ)) := by
    change toColex (Finsupp.equivMapDomain (Equiv.mulLeft q)
      (Finsupp.single 1 (1 : ℤ))) = _
    rw [Finsupp.equivMapDomain_single]
    simp
  rw [hm]
  refine Finsupp.Colex.lt_iff.mpr ⟨q, ?_, ?_⟩
  · intro j hj
    change (Finsupp.single (1 : Q) (1 : ℤ)) j = (Finsupp.single q (1 : ℤ)) j
    rw [Finsupp.single_eq_of_ne (hq.trans hj).ne', Finsupp.single_eq_of_ne hj.ne']
  · change (Finsupp.single (1 : Q) (1 : ℤ)) q < (Finsupp.single q (1 : ℤ)) q
    simp [hq.ne']

end Lamp

variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

theorem lampCoords (D : Subgroup G) (hD : Conv D) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : LinearOrder X) (_ : IsOrderedAddMonoid X)
      (lin : Subgroup.normalizer (D : Set G) →* (X ≃+o X)),
      (∀ d : Subgroup.normalizer (D : Set G), (d : G) ∈ D → lin d = 1) ∧
      ∃ v : X, 0 < v ∧ ∀ x : Subgroup.normalizer (D : Set G),
        1 < (x : G) → (x : G) ∉ D → v < lin x v := by
  let S := Subgroup.normalizer (D : Set G)
  let _ : MulLeftMono S := ⟨fun g a b hab => mul_le_mul_right (show (a:G) ≤ (b:G) from hab) g.val⟩
  let _ : MulRightMono S := ⟨fun g a b hab => mul_le_mul_left (show (a:G) ≤ (b:G) from hab) g.val⟩
  have hc : Conv (D.subgroupOf S) := by
    constructor
    intro x hx y hy z hz
    exact hD.out (x := (x : G)) (y := (y : G)) hx hy (a := (z : G)) hz
  obtain ⟨Q, _, _, _, _, π, _, mono, ker⟩ := convQuotient (D.subgroupOf S) hc
  refine ⟨Lamp.Points Q, inferInstance, inferInstance, inferInstance,
    Lamp.act.comp π, ?_, Lamp.origin Q, Lamp.origin_pos, ?_⟩
  · intro d hd
    rw [MonoidHom.comp_apply, (ker d).mpr hd, map_one]
  · intro x hx hn
    apply Lamp.expand
    have he : π x ≠ 1 := fun h => hn ((ker x).mp h)
    have hle : 1 ≤ π x := by simpa using mono (show (1 : S) ≤ x from hx.le)
    exact lt_of_le_of_ne hle he.symm

end K228

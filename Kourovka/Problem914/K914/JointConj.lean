import K914.JointOpposite

/-! # Conjugating joint kernels by the complementary block -/

set_option autoImplicit false
namespace K914
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {ι : Type} {π P : Set ℕ}
variable {F : ι → Subgroup G} {i j k : ι} {x y z a b c d e : G}

namespace Reduced
variable (h : Reduced π F)
variable (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))

theorem commute_of_act (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j)
    (he : h.act i b x = x) : Commute x b := by
  obtain ⟨v, hv, hs⟩ := h.act_swap hij hx hb
  apply h.fixed hij hx hb
  rw [mul_assoc, hs, he, inv_mul_cancel_left]
  exact le_rest hij.symm hv

include h laws
theorem disp_trans (hij : i ≠ j) (hx : x ∈ F i) (hy : y ∈ F i) (hz : z ∈ F i)
    (hu : PairKer P (F i) (F j) (primary P (x⁻¹*y)))
    (hv : PairKer P (F i) (F j) (primary P (y⁻¹*z))) :
    PairKer P (F i) (F j) (primary P (x⁻¹*z)) := by
  have hx' := (F i).mul_mem ((F i).inv_mem hx) hy
  have hy' := (F i).mul_mem ((F i).inv_mem hy) hz
  have hw := (laws i j hij).ker_mul hu hv
  rw [← primary_mul P (h.torsion i _ hx').1 (h.torsion i _ hy').1 (h.ab i _ hx' _ hy'),
    mul_assoc, mul_inv_cancel_left] at hw
  exact hw

theorem conj_disp (hik : i ≠ k) (hjk : j ≠ k)
    (ha : PairKer P (F i) (F k) a) (hb : b ∈ F j) (he : e ∈ F j)
    (hprod : b*a*b⁻¹ = d*e⁻¹) (hx : x ∈ F k) :
    PairKer Pᶜ (F k) (F j) (primary Pᶜ (x⁻¹ * h.act k d x)) := by
  have hd : d = b*a*b⁻¹*e := by rw [hprod, inv_mul_cancel_right]
  rw [hd, h.act_mul, h.act_mul, h.act_mul]
  refine h.disp_trans laws hjk.symm hx (h.act_mem k e x) (h.act_mem ..)
    (h.act_disp laws Pᶜ hjk.symm hx he) ?_
  refine h.disp_trans laws hjk.symm (h.act_mem ..) (h.act_mem k b⁻¹ (h.act k e x))
    (h.act_mem ..) (h.act_disp laws Pᶜ hjk.symm (h.act_mem ..) ((F j).inv_mem hb)) ?_
  let y := h.act k b⁻¹ (h.act k e x)
  have hy : y ∈ F k := h.act_mem ..
  refine h.disp_trans laws hjk.symm hy (h.act_mem k a y) (h.act_mem ..) ?_
    (h.act_disp laws Pᶜ hjk.symm (h.act_mem ..) hb)
  rw [(h.act_ker laws hik.symm hy ha).primary_eq_one disjoint_compl_right]
  exact pairKer_one ..

theorem joint_other_first (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hak : PairKer P (F i) (F k) a)
    (hb : b ∈ F j) (hp : PiElem Pᶜ b)
    (hd : PairKer P (F i) (F j) d) (he : PairKer P (F j) (F i) e)
    (hprod : b*a*b⁻¹ = d*e⁻¹)
    (hcomm : ∀ c ∈ jointKer Pᶜ (F k) (F i) (F j), Commute e c) :
    PairKer P (F i) (F k) d := by
  have hcentral : ∀ c ∈ jointKer Pᶜ (F k) (F i) (F j), Commute c d := by
    intro c hc
    have hc₀ := ((h.mem_jointKer laws Pᶜ hik.symm hjk.symm).mp hc).1.1
    have hc' : c ∈ jointKer Pᶜ (F k) (F j) (F i) := by
      rw [jointKer_comm]
      exact hc
    have hu := (h.joint_same laws hjk.symm hik.symm hij.symm hc'
      ((F j).inv_mem hb) hp.inv).1
    have hv := ((h.mem_jointKer laws Pᶜ hjk.symm hik.symm).mp hu).2
    have hcv := (laws i k hik).opposite hak hv disjoint_compl_right
    apply h.commute_of_act hik.symm hc₀ hd.1
    calc
      h.act k d c = h.act k (b*a*b⁻¹*e) c := by rw [hprod, inv_mul_cancel_right]
      _ = c := by
        rw [h.act_mul, h.act_of_commute hjk.symm hc₀ he.1 (hcomm c hc).symm,
          h.act_mul, h.act_mul, h.act_of_commute hik.symm hv.1 hak.1 hcv.symm,
          h.act_act_inv _ hc₀]
  apply h.ker_of_act laws hik.symm hd.1 hd.2.1
  intro x hx
  apply h.act_fixed_primary laws hik.symm hx hd.1 hd.2.1
  apply hcentral
  exact (h.mem_jointKer laws Pᶜ hik.symm hjk.symm).mpr
    ⟨h.act_disp laws Pᶜ hik.symm hx hd.1,
      h.conj_disp laws hik hjk hak hb he.1 hprod hx⟩

theorem joint_other_second (hik : i ≠ k) (hjk : j ≠ k)
    (hak : PairKer P (F i) (F k) a) (hb : b ∈ F j)
    (hd : PairKer P (F i) (F k) d) (he : PairKer P (F j) (F i) e)
    (hprod : b*a*b⁻¹ = d*e⁻¹) : PairKer P (F j) (F k) e⁻¹ := by
  have hei := (F j).inv_mem he.1
  have hep := he.2.1.inv
  apply h.ker_of_act laws hjk.symm hei hep
  intro x hx
  apply h.act_fixed_disp laws hjk.symm hx hei hep
  have hz := h.act_mem k b⁻¹ x
  have hw := h.act_twist laws hjk.symm hz (h.act_mem ..) hb
    (h.act_ker laws hik.symm hz hak) hei hep
  rw [h.act_act_inv b hx, ← h.act_mul, ← h.act_mul, hprod, h.act_mul] at hw
  refine ((laws k j hjk.symm).comm_congr (h.ratio_mem hx e⁻¹)
    ((F k).mul_mem ((F k).inv_mem hx) (h.act_mem k d (h.act k e⁻¹ x))) hei hep ?_).mpr hw
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  exact h.act_ker laws hik.symm (h.act_mem ..) hd

theorem joint_other (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a ∈ jointKer P (F i) (F j) (F k)) (hb : b ∈ F j) (hp : PiElem Pᶜ b) :
    h.act i b a ∈ jointKer P (F i) (F j) (F k) ∧
    ∃ d ∈ jointKer P (F j) (F i) (F k), b*a*b⁻¹ = h.act i b a*d := by
  obtain ⟨haj, hak⟩ := (h.mem_jointKer laws P hij hik).mp ha
  obtain ⟨hd, he, hprod⟩ := h.pair_conj laws hij haj hb
  have hd' := h.joint_other_first laws hij hik hjk hak hb hp hd he hprod (by
    intro c hc
    exact h.joint_disp_commute laws hij hik hjk ((jointKer ..).inv_mem ha) hc
      ((F j).inv_mem hb))
  have he' := h.joint_other_second laws hik hjk hak hb hd' he hprod
  exact ⟨(h.mem_jointKer laws P hij hik).mpr ⟨hd, hd'⟩, _,
    (h.mem_jointKer laws P hij.symm hjk).mpr ⟨(laws j i hij.symm).ker_inv he, he'⟩, hprod⟩

/-- Both coordinates of a conjugate lie in the corresponding joint kernels. -/
theorem joint_conj (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a ∈ jointKer P (F i) (F j) (F k)) (hb : b ∈ F j) :
    h.act i b a ∈ jointKer P (F i) (F j) (F k) ∧
    ∃ d ∈ jointKer P (F j) (F i) (F k), b*a*b⁻¹ = h.act i b a*d := by
  obtain ⟨hu, d, hd, he⟩ := h.joint_other laws hij hik hjk ha
    (primary_mem Pᶜ hb) (primary_piElem ..)
  obtain ⟨hv, e, he', hf⟩ := h.joint_same laws hij hik hjk hu
    (primary_mem P hb) (primary_piElem ..)
  have hc := h.ab j _ (primary_mem P hb)
    _ (((h.mem_jointKer laws P hij.symm hjk).mp hd).1.1)
  have hact : h.act i b a = h.act i (primary P b) (h.act i (primary Pᶜ b) a) := by
    rw [← h.act_mul, primary_mul_compl P (h.torsion j _ hb).1]
  rw [hact]
  refine ⟨hv, e*d, (jointKer ..).mul_mem he' hd, ?_⟩
  calc
    b*a*b⁻¹ = primary P b * (primary Pᶜ b*a*(primary Pᶜ b)⁻¹) * (primary P b)⁻¹ := by
      conv_lhs => rw [← primary_mul_compl P (h.torsion j _ hb).1]
      group
    _ = _ := by
      rw [he, ← mul_assoc, mul_assoc _ d, hc.inv_left.symm.eq, ← mul_assoc, hf, mul_assoc]

end Reduced
end K914

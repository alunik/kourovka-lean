import K914.JointDefs

/-! # Opposite kernels and conjugation by elements in the same block -/

set_option autoImplicit false
namespace K914
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {ι : Type} {π P : Set ℕ}
variable {F : ι → Subgroup G} {i j k : ι} {x y z a b c d e : G}

theorem PiElem.compl_ratio (P : Set ℕ) (hx : IsOfFinOrder x) :
    PiElem P (x⁻¹ * primary Pᶜ x) := by
  have hr : primary Pᶜ x * primary P x = x := by
    rw [(commute_primary Pᶜ P (Commute.refl x)).eq, primary_mul_compl P hx]
  have he : x⁻¹ * primary Pᶜ x = (primary P x)⁻¹ := by
    calc
      _ = (primary Pᶜ x * primary P x)⁻¹ * primary Pᶜ x := by rw [hr]
      _ = _ := by group
  rw [he]
  exact (primary_piElem P x).inv

namespace Reduced
variable (h : Reduced π F)
variable (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
include h laws

theorem act_fixed_primary (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j)
    (hp : PiElem P b) (he : Commute (primary Pᶜ (x⁻¹ * h.act i b x)) b) :
    PiElem P (x⁻¹ * h.act i b x) := by
  apply h.act_fixed_disp laws hij hx hb hp
  have hr := h.ratio_mem hx b
  apply ((laws i j hij).comm_congr hr (primary_mem Pᶜ hr) hb hp
    (PiElem.compl_ratio P (h.torsion i _ hr).1)).mpr
  rw [commutatorElement_def, he.eq, mul_inv_cancel_right, mul_inv_cancel]
  exact piElem_one P G

/-- Opposite kernels on the two outside factors commute, and the entire
displacement in the middle factor commutes with the opposite kernel. -/
theorem joint_disp_commute (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a ∈ jointKer P (F i) (F j) (F k))
    (hc : c ∈ jointKer Pᶜ (F k) (F i) (F j)) (hx : x ∈ F j) :
    Commute (x⁻¹ * h.act j a x) c := by
  obtain ⟨haj, hak⟩ := (h.mem_jointKer laws P hij hik).mp ha
  obtain ⟨hci, hcj⟩ := (h.mem_jointKer laws Pᶜ hik.symm hjk.symm).mp hc
  have hac := (laws i k hik).opposite hak hci disjoint_compl_right
  apply h.act_comm_ratio laws hjk hx (h.act_mem ..) hcj.1
  have hp := h.act_ker laws hij.symm hx haj
  have hq := h.act_ker laws hjk hx hcj
  have hp' := h.act_ker laws hij.symm (h.act_mem j c x) haj
  have hq' := h.act_ker laws hjk (h.act_mem j a x) hcj
  have h₁ := primary_eq_of_mul hp hq' disjoint_compl_right
    (h.ab j _ (h.ratio_mem hx a) _ (h.ratio_mem (h.act_mem ..) c))
  have h₂ := primary_eq_of_mul hp' hq disjoint_compl_right
    (h.ab j _ (h.ratio_mem (h.act_mem ..) a) _ (h.ratio_mem hx c))
  rw [(h.ab j _ (h.ratio_mem (h.act_mem j c x) a) _ (h.ratio_mem hx c)).eq] at h₂
  rw [mul_assoc, mul_inv_cancel_left, ← h.act_commute j hac x] at h₁
  rw [mul_assoc, mul_inv_cancel_left] at h₂
  rw [← h.act_commute j hac x]
  exact h₁.symm.trans h₂

/-- The two factors of b a b⁻¹ always lie in their pair kernels. -/
theorem pair_conj (hij : i ≠ j) (ha : PairKer P (F i) (F j) a) (hb : b ∈ F j) :
    PairKer P (F i) (F j) (h.act i b a) ∧
    PairKer P (F j) (F i) ((b⁻¹)⁻¹ * h.act j a⁻¹ b⁻¹) ∧
    b*a*b⁻¹ = h.act i b a * ((b⁻¹)⁻¹ * h.act j a⁻¹ b⁻¹)⁻¹ := by
  have hpa := (h.act_swap_iff laws hij ha.1 hb).mp (ha.2.2 b hb)
  have hda := h.act_disp laws P hij ha.1 hb
  rw [hpa.primary_eq_self] at hda
  have ha' := (laws i j hij).ker_mul ha hda
  rw [mul_inv_cancel_left] at ha'
  have hai := (laws i j hij).ker_inv ha
  have hpb := h.act_ker laws hij.symm ((F j).inv_mem hb) hai
  have hdb := h.act_disp laws P hij.symm ((F j).inv_mem hb) hai.1
  rw [hpb.primary_eq_self] at hdb
  refine ⟨ha', hdb, ?_⟩
  obtain ⟨v, hv, he⟩ := h.act_swap hij ha.1 hb
  have he' : a⁻¹*b⁻¹ = v⁻¹*(h.act i b a)⁻¹ := by
    simpa using congrArg Inv.inv he
  rw [h.act_of_swap hij.symm ((F j).inv_mem hb) ((F j).inv_mem hv)
    ((F i).inv_mem (h.act_mem ..)) he', he]
  group

omit laws in
theorem ratio_trans_pi (hx : x ∈ F i) (hy : y ∈ F i) (hz : z ∈ F i)
    (hu : PiElem P (x⁻¹*y)) (hv : PiElem P (y⁻¹*z)) : PiElem P (x⁻¹*z) := by
  have hc := h.ab i _ ((F i).mul_mem ((F i).inv_mem hx) hy)
    _ ((F i).mul_mem ((F i).inv_mem hy) hz)
  simpa only [mul_assoc, mul_inv_cancel_left] using hu.mul hv hc

omit laws in
theorem primary_ratio_eq (hx : x ∈ F i) (hy : y ∈ F i) (hz : z ∈ F i)
    (he : PiElem P (y⁻¹*z)) :
    primary Pᶜ (x⁻¹*y) = primary Pᶜ (x⁻¹*z) := by
  have hu := (F i).mul_mem ((F i).inv_mem hx) hy
  have hv := (F i).mul_mem ((F i).inv_mem hy) hz
  have hm := primary_mul Pᶜ (h.torsion i _ hu).1 he.1 (h.ab i _ hu _ hv)
  rw [he.primary_eq_one disjoint_compl_right, mul_one, mul_assoc, mul_inv_cancel_left] at hm
  exact hm.symm

theorem joint_same_core (hik : i ≠ k) (hjk : j ≠ k) (hak : PairKer P (F i) (F k) a)
    (hb : b ∈ F j) (hp : PiElem P b)
    (hd : PairKer P (F i) (F j) d) (he : PairKer P (F j) (F i) e)
    (hprod : b*a*b⁻¹ = d*e⁻¹)
    (hcomm : ∀ c ∈ jointKer Pᶜ (F k) (F i) (F j), Commute e c) :
    PairKer P (F i) (F k) d ∧ PairKer P (F j) (F k) e := by
  have hratio : ∀ x ∈ F k, PiElem P ((h.act k e x)⁻¹ * h.act k d x) := by
    intro x hx
    let z := h.act k b⁻¹ (h.act k e x)
    have hz : z ∈ F k := h.act_mem ..
    have hr := h.act_ratio_pi laws hjk.symm hz (h.act_mem k a z) hb hp
      (h.act_ker laws hik.symm hz hak)
    have hu : h.act k b z = h.act k e x := h.act_act_inv _ (h.act_mem ..)
    have hv : h.act k b (h.act k a z) = h.act k d x := by
      unfold z
      rw [← h.act_mul, ← h.act_mul, hprod, h.act_mul,
        h.act_inv_act _ hx]
    rwa [hu, hv] at hr
  have he' : ∀ x ∈ F k, PiElem P (x⁻¹ * h.act k e x) := by
    intro x hx
    apply h.act_fixed_primary laws hjk.symm hx he.1 he.2.1
    apply Commute.symm
    apply hcomm
    apply (h.mem_jointKer laws Pᶜ hik.symm hjk.symm).mpr
    refine ⟨?_, h.act_disp laws Pᶜ hjk.symm hx he.1⟩
    rw [h.primary_ratio_eq hx (h.act_mem ..) (h.act_mem ..) (hratio x hx)]
    exact h.act_disp laws Pᶜ hik.symm hx hd.1
  refine ⟨h.ker_of_act laws hik.symm hd.1 hd.2.1 ?_,
    h.ker_of_act laws hjk.symm he.1 he.2.1 he'⟩
  intro x hx
  exact h.ratio_trans_pi hx (h.act_mem ..) (h.act_mem ..) (he' x hx) (hratio x hx)

theorem joint_same (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : a ∈ jointKer P (F i) (F j) (F k)) (hb : b ∈ F j) (hp : PiElem P b) :
    h.act i b a ∈ jointKer P (F i) (F j) (F k) ∧
    ∃ d ∈ jointKer P (F j) (F i) (F k), b*a*b⁻¹ = h.act i b a*d := by
  obtain ⟨haj, hak⟩ := (h.mem_jointKer laws P hij hik).mp ha
  obtain ⟨hd, he, hprod⟩ := h.pair_conj laws hij haj hb
  have hh := h.joint_same_core laws hik hjk hak hb hp hd he hprod (by
    intro c hc
    exact h.joint_disp_commute laws hij hik hjk ((jointKer ..).inv_mem ha) hc
      ((F j).inv_mem hb))
  exact ⟨(h.mem_jointKer laws P hij hik).mpr ⟨hd, hh.1⟩, _,
    (jointKer ..).inv_mem ((h.mem_jointKer laws P hij.symm hjk).mpr ⟨he, hh.2⟩), hprod⟩

end Reduced
end K914

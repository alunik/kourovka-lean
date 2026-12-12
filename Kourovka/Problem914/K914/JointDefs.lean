import K914.Family
import K914.PairDefs

/-! # Coordinates and kernels in a reduced family -/

set_option autoImplicit false

namespace K914
open scoped commutatorElement

universe u
variable {G : Type u} [Group G] {ι : Type} {π P : Set ℕ}
variable {F : ι → Subgroup G} {i j k : ι} {x y z b c : G}

/-- A joint kernel for three factors. The generating set is a subgroup under the pair laws. -/
def jointKer (P : Set ℕ) (A B C : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | PairKer P A B x ∧ PairKer P A C x}

def jointProd (P : Set ℕ) (A B C : Subgroup G) : Subgroup G :=
  jointKer P C A B ⊔ (jointKer P A B C ⊔ jointKer P B A C)

theorem jointKer_comm (P : Set ℕ) (A B C : Subgroup G) :
    jointKer P A B C = jointKer P A C B := by
  simp only [jointKer, and_comm]

theorem pairKer_one (P : Set ℕ) (A B : Subgroup G) : PairKer P A B 1 := by
  refine ⟨A.one_mem, piElem_one P G, fun b _ => ?_⟩
  rw [commutatorElement_one_left]
  exact piElem_one P G

namespace Reduced
variable (h : Reduced π F)

noncomputable def act (i : ι) (g x : G) : G :=
  (h.first i (g*x)).choose

theorem act_mem (i : ι) (g x : G) : h.act i g x ∈ F i :=
  (h.first i (g*x)).choose_spec.1

theorem act_fact (i : ι) (g x : G) : ∃ r ∈ rest F i, g*x = h.act i g x*r :=
  (h.first i (g*x)).choose_spec.2

theorem act_of_eq {g r : G} (hy : y ∈ F i) (hr : r ∈ rest F i)
    (he : g*x = y*r) : h.act i g x = y := by
  obtain ⟨s, hs, hs'⟩ := h.act_fact i g x
  exact h.unique (h.act_mem i g x) hy hs hr (hs'.symm.trans he)

theorem act_of_swap (hij : i ≠ j) (_hx : x ∈ F i) (hy : y ∈ F i) (hc : c ∈ F j)
    (he : b*x = y*c) : h.act i b x = y :=
  h.act_of_eq hy (le_rest hij.symm hc) he

theorem act_swap (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j) :
    ∃ c ∈ F j, b*x = h.act i b x*c := by
  obtain ⟨y, hy, c, hc, he⟩ := h.swap i j b hb x hx
  exact ⟨c, hc, by rw [h.act_of_swap hij hx hy hc he, he]⟩

theorem act_one (hx : x ∈ F i) : h.act i 1 x = x :=
  h.act_of_eq hx (Subgroup.one_mem _) (by simp)

theorem act_mul (i : ι) (g r x : G) : h.act i (g*r) x = h.act i g (h.act i r x) := by
  obtain ⟨u, hu, hu'⟩ := h.act_fact i r x
  obtain ⟨v, hv, hv'⟩ := h.act_fact i g (h.act i r x)
  exact h.act_of_eq (h.act_mem ..) ((rest F i).mul_mem hv hu)
    (by rw [mul_assoc, hu', ← mul_assoc, hv', mul_assoc])

theorem act_inv_act (b : G) (hx : x ∈ F i) : h.act i b⁻¹ (h.act i b x) = x := by
  rw [← h.act_mul, inv_mul_cancel, h.act_one hx]

theorem act_act_inv (b : G) (hx : x ∈ F i) : h.act i b (h.act i b⁻¹ x) = x := by
  rw [← h.act_mul, mul_inv_cancel, h.act_one hx]

theorem act_of_commute (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j)
    (hc : Commute x b) : h.act i b x = x :=
  h.act_of_swap hij hx hx hb hc.eq.symm

theorem act_commute (i : ι) (hc : Commute b c) (x : G) :
    h.act i b (h.act i c x) = h.act i c (h.act i b x) := by
  rw [← h.act_mul, hc.eq, h.act_mul]

theorem ratio_mem (hx : x ∈ F i) (b : G) : x⁻¹ * h.act i b x ∈ F i :=
  (F i).mul_mem ((F i).inv_mem hx) (h.act_mem ..)

theorem mem_jointKer (_h : Reduced π F) (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
    (P : Set ℕ) (hij : i ≠ j) (hik : i ≠ k) :
    x ∈ jointKer P (F i) (F j) (F k) ↔
      PairKer P (F i) (F j) x ∧ PairKer P (F i) (F k) x := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨pairKer_one .., pairKer_one ..⟩
    | mul x y _ _ hx hy =>
      exact ⟨(laws i j hij).ker_mul hx.1 hy.1, (laws i k hik).ker_mul hx.2 hy.2⟩
    | inv x _ hx =>
      exact ⟨(laws i j hij).ker_inv hx.1, (laws i k hik).ker_inv hx.2⟩
  · exact fun hx => Subgroup.subset_closure hx

variable (laws : ∀ i j, i ≠ j → PairLaws (F i) (F j))
include h laws

theorem act_disp (P : Set ℕ) (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j) :
    PairKer P (F i) (F j) (primary P (x⁻¹ * h.act i b x)) := by
  obtain ⟨c, hc, he⟩ := h.act_swap hij hx hb
  exact (laws i j hij).disp P hx hb (h.act_mem ..) hc he

theorem act_swap_iff (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j) :
    PiElem P ⁅x,b⁆ ↔ PiElem P (x⁻¹ * h.act i b x) := by
  obtain ⟨c, hc, he⟩ := h.act_swap hij hx hb
  exact (laws i j hij).swap_iff hx hb (h.act_mem ..) hc he

theorem act_ker (hij : i ≠ j) (hx : x ∈ F i) (hb : PairKer P (F j) (F i) b) :
    PiElem P (x⁻¹ * h.act i b x) := by
  apply (h.act_swap_iff laws hij hx hb.1).mp
  rw [← commutatorElement_inv]
  exact (hb.2.2 x hx).inv

theorem ker_of_act (hij : i ≠ j) (hb : b ∈ F j) (hp : PiElem P b)
    (he : ∀ x ∈ F i, PiElem P (x⁻¹ * h.act i b x)) : PairKer P (F j) (F i) b := by
  refine ⟨hb, hp, fun x hx => ?_⟩
  rw [← commutatorElement_inv]
  exact ((h.act_swap_iff laws hij hx hb).mpr (he x hx)).inv

theorem act_ratio_pi (hij : i ≠ j) (hx : x ∈ F i) (hz : z ∈ F i) (hb : b ∈ F j)
    (hp : PiElem P b) (he : PiElem P (x⁻¹*z)) :
    PiElem P ((h.act i b x)⁻¹ * h.act i b z) := by
  obtain ⟨c, hc, h₁⟩ := h.act_swap hij hx hb
  obtain ⟨d, hd, h₂⟩ := h.act_swap hij hz hb
  exact (laws i j hij).ratio_pi hx hb (h.act_mem ..) hc h₁ hz (h.act_mem ..) hd h₂ hp he

theorem act_twist (hij : i ≠ j) (hx : x ∈ F i) (hz : z ∈ F i) (hb : b ∈ F j)
    (he : PiElem P (x⁻¹*z)) (hc : c ∈ F j) (hp : PiElem P c) :
    PiElem P ⁅(h.act i b x)⁻¹ * h.act i b z, c⁆ := by
  obtain ⟨u, hu, h₁⟩ := h.act_swap hij hx hb
  obtain ⟨v, hv, h₂⟩ := h.act_swap hij hz hb
  exact (laws i j hij).twist hx hb (h.act_mem ..) hu h₁ hz (h.act_mem ..) hv h₂ he hc hp

theorem act_fixed_disp (hij : i ≠ j) (hx : x ∈ F i) (hb : b ∈ F j)
    (hp : PiElem P b) (he : PiElem P ⁅x⁻¹ * h.act i b x,b⁆) :
    PiElem P (x⁻¹ * h.act i b x) := by
  obtain ⟨c, hc, hs⟩ := h.act_swap hij hx hb
  exact (laws i j hij).fixed_disp hx hb (h.act_mem ..) hc hs hp he

theorem act_comm_ratio (hij : i ≠ j) (hx : x ∈ F i) (hz : z ∈ F i) (hb : b ∈ F j)
    (he : x⁻¹*z = (h.act i b x)⁻¹ * h.act i b z) : Commute (x⁻¹*z) b := by
  obtain ⟨u, hu, h₁⟩ := h.act_swap hij hx hb
  obtain ⟨v, hv, h₂⟩ := h.act_swap hij hz hb
  exact (laws i j hij).comm_ratio hx hb (h.act_mem ..) hu h₁ hz (h.act_mem ..) hv h₂ he

end Reduced
end K914
